import FinalValue
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

variable {b : Frame} {x y : Body} {z : Old} {v : Values} {X : History}

theorem projectRead (ok : Consistent (program b x y z v) X) {r}
    (a : (b.program x y).access r = .read) :
    X.readsFrom (embed r) = embed ((down X).readsFrom r) := by
  have eq := ok.rfSameAddress (r:=embed r) a
  simp only [down]
  cases t : X.readsFrom (embed r) with
  | inl => rfl
  | inr => rw [t] at eq;cases eq

theorem projected (ok : Consistent (program b x y z v) X) :
    Consistent (b.program x y) (down X) := by
  constructor
  · intro r a
    have w := ok.rfIsWrite (r:=embed r) a
    rw [projectRead ok a] at w
    exact w
  · intro r a
    have w := ok.rfSameAddress (r:=embed r) a
    rw [projectRead ok a] at w
    exact Sum.inl.inj w
  · intro r a
    have w := ok.valueAgreement (r:=embed r) a
    rw [projectRead ok a] at w
    exact w
  · intro a c e
    exact ok.programOrderCausal (a:=embed a) (b:=embed c) e
  · intro r a p q _
    have sync := ok.directSyncCausal (r:=embed r) a
    rw [projectRead ok a] at sync
    exact sync p q trivial
  · exact fun a c => ok.causeTrans a c
  · exact fun a => ok.causeIrrefl (embed a)
  · intro a c w
    have t := ok.coherenceTyped (a:=embed a) (b:=embed c) w
    exact ⟨t.1,t.2.1,Sum.inl.inj t.2.2⟩
  · exact fun a c => ok.coherenceTrans a c
  · exact fun a => ok.coherenceIrrefl (embed a)
  · intro a c p q eq ne
    exact ok.coherenceTotal (a:=embed a) (b:=embed c) p q (congrArg Sum.inl eq)
      (fun e => ne (Sum.inl.inj e))
  · intro a c p q eq t
    exact ok.causalWritesCoherent (a:=embed a) (b:=embed c) p q (congrArg Sum.inl eq) t
  · intro a c p q eq u w
    exact ok.initializationCoherent (a:=embed a) (b:=embed c) p q (congrArg Sum.inl eq) u w
  · intro a c ca comm
    apply ok.noCommunicationCycle (a:=embed a) (b:=embed c) ca
    cases comm with
    | readsFrom r =>
      rw [←projectRead ok r]
      exact .readsFrom r
    | fromRead r w =>
      refine Communication.fromRead (r:=embed c) r ?_
      rw [projectRead ok r];exact w

-- Reports, delivery, and source correspondence are the input contracts.
-- No reads-from premise is needed for the output planes or shared tile.
structure Contracts (b : Frame) (x y : Body) (z : Old) (v : Values) (X : History) : Prop where
  ok : Consistent (program b x y z v) X
  sparse : b.p.Complete x (Frame.left (down X))
  path : b.s.FitsRun b.s.payload y (Frame.right (down X))
  rounds : b.Rounds (down X)
  input : ∀ j c, b.Transport x y (down X) j c
  edges : Flow b X
  compute : ∀ j p, v j p = data b X j p

theorem Contracts.run (e : Contracts b x y z v X) (h : Layout b) : Run b x y z v X :=
  ⟨e.ok,h.valid.sound (projected e.ok) e.sparse e.path e.rounds e.input,e.edges,e.compute⟩

theorem Run.contracts (e : Run b x y z v X) : Contracts b x y z v X :=
  ⟨e.ok,e.joint.sparse,e.joint.dense,e.joint.rounds,e.joint.transfer,e.flow,e.computed⟩

#assert_proof_axioms Contracts.run
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
