import FinalTime
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

variable {b : Frame} (g : Cut b) (f : Nat → Nat)

def tick := Sum.elim (b.stamp f) (time b)
def marked := Sum.elim (g.late f) (fun e => g.low < time b e)
def rel (u v : Bus) := tick (b:=b) f u < tick (b:=b) f v ∧ (marked g f u → marked g f v)

noncomputable def lift (x y : Body) (z : Old) (v : Values) : History where
  readsFrom := Sum.elim (embed ∘ (g.run x y f).readsFrom) (add ∘ src)
  readValue := Sum.elim (g.run x y f).readValue (value z v ∘ src)
  coherence a c := match a,c with
    | .inl u,.inl w => (g.run x y f).coherence u w
    | .inr u,.inr w => coh b u w
    | _,_ => False
  cause := rel g f

theorem project (x y : Body) (z : Old) (v : Values) :
    down (lift g f x y z v) = g.run x y f := rfl

variable {g f} {x y : Body} {z : Old} {v : Values}

theorem consistent (h : Layout b) (e : b.Joint x y (g.run x y f)) :
    Consistent (program b x y z v) (lift g f x y z v) := by
  have a := e.ok
  constructor
  · rintro (r|r) rd
    · exact a.rfIsWrite rd
    · change access r = .read at rd
      cases r <;> first | contradiction | rfl
  · rintro (r|r) rd
    · exact congrArg Sum.inl (a.rfSameAddress rd)
    · change access r = .read at rd
      cases r <;> first | contradiction | rfl
  · rintro (r|r) rd
    · exact a.valueAgreement rd
    · rfl
  · rintro (u|u) (w|w) po <;> try contradiction
    exact a.programOrderCausal po
  · rintro (r|r) rd release acquire scope
    · exact a.directSyncCausal rd release acquire scope
    · exact False.elim acquire
  · exact fun p q => ⟨Nat.lt_trans p.1 q.1,fun t => q.2 (p.2 t)⟩
  · exact fun _ p => Nat.lt_irrefl _ p.1
  · rintro (u|u) (w|w) c <;> try contradiction
    · obtain ⟨p,q,r⟩ := a.coherenceTyped c
      exact ⟨p,q,congrArg Sum.inl r⟩
    · exact ⟨c.1,c.2.1,congrArg Sum.inr c.2.2.1⟩
  · rintro (u|u) (w|w) (r|r) p q <;> try contradiction
    · exact a.coherenceTrans p q
    · exact ⟨p.1,q.2.1,p.2.2.1.trans q.2.2.1,Nat.lt_trans p.2.2.2 q.2.2.2⟩
  · rintro (u|u) p
    · exact a.coherenceIrrefl _ p
    · exact Nat.lt_irrefl _ p.2.2.2
  · rintro (u|u) (w|w) p q addr ne
    · exact a.coherenceTotal p q (Sum.inl.inj addr) (fun t => ne (congrArg embed t))
    · cases addr
    · cases addr
    · have eq := Sum.inr.inj addr
      rcases Nat.lt_trichotomy (time b u) (time b w) with l|t|r
      · exact .inl ⟨p,q,eq,l⟩
      · exact False.elim (ne (congrArg add (h.uniqueTime p q eq t)))
      · exact .inr ⟨q,p,eq.symm,r⟩
  · rintro (u|u) (w|w) p q addr c
    · exact a.causalWritesCoherent p q (Sum.inl.inj addr) c
    · cases addr
    · cases addr
    · exact ⟨p,q,Sum.inr.inj addr,c.1⟩
  · rintro (u|u) (w|w) p q addr ini other
    · exact a.initializationCoherent p q (Sum.inl.inj addr) ini other
    · cases addr
    · cases addr
    · refine ⟨p,q,Sum.inr.inj addr,?_⟩
      change init u at ini
      change ¬ init w at other
      change access w = .write at q
      cases u <;> cases w <;> try contradiction
      · rename_i j k
        exact Nat.add_pos_right _ (Layout.limit k).1
  · intro u w cause comm
    cases comm with
    | @readsFrom r rd =>
      cases u with
      | inl r => exact a.noCommunicationCycle cause (.readsFrom rd)
      | inr r => exact Nat.lt_asymm (h.before (r:=r) rd) cause.1
    | @fromRead r w rd co =>
      cases u <;> cases w <;> try contradiction
      · exact a.noCommunicationCycle cause (.fromRead rd co)
      · exact Nat.lt_asymm (h.later rd co) cause.1

#assert_proof_axioms consistent
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
