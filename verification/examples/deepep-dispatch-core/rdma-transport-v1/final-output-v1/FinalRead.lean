import FinalSchedule
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Run
variable {b : Frame} {x y : Body} {z : Old} {v : Values} {X : History} (e : Run b x y z v X)
include e

theorem delivered (j : J) (p : Port) : X.cause (item j p) (fetch j p) := by
  cases p with
  | tile w =>
    exact e.ok.causeTrans (e.flow.ready j w)
      (e.ok.causeTrans (e.flow.issue j) (e.flow.pull j w))
  | out a =>
    exact e.ok.causeTrans (e.flow.joined j a) (e.ok.causeTrans (e.flow.refund j)
      (e.ok.causeTrans (e.flow.returned j) (e.flow.next j a)))

theorem retired {i j : J} (lt : i.val < j.val) (w w' : W) :
    X.cause (fetch i (.tile w)) (item j (.tile w')) :=
  e.ok.causeTrans (e.flow.store i w)
    (e.ok.causeTrans (e.flow.complete i w) (e.ok.causeTrans (e.flow.waited i)
      (e.ok.causeTrans (e.flow.reuse i j lt w') (e.flow.fill j w'))))

-- Cover every write in the augmented graph, including initial contents
-- and any prior or future generation of the same 1536-byte tile.
theorem source (h : Layout b) (j : J) (p : Port) :
    X.readsFrom (fetch j p) = item j p := by
  apply e.ok.readsFromUnique (by rfl) (e.delivered j p)
  rintro (u|w) wr eq
  · cases eq
  have same : address b w = location b j p := Sum.inr.inj eq
  change access w = .write at wr
  cases w <;> try contradiction
  · exact .inr (.inl (e.ok.initializationCoherent wr rfl eq trivial (by simp [program,item,add,init])))
  rename_i i q
  have field : q = p := congrArg Prod.snd same
  subst q
  cases p with
  | out a =>
    have id := h.inject (show dst b i = dst b j from congrArg Prod.fst same)
    subst i
    exact .inl rfl
  | tile w =>
    rcases Nat.lt_trichotomy i.val j.val with l|t|r
    · exact .inr (.inl (e.ok.causalWritesCoherent wr rfl eq
        (e.ok.causeTrans (e.delivered i (.tile w)) (e.retired l w w))))
    · rw [Fin.ext t];exact .inl rfl
    · exact .inr (.inr (e.retired r w w))

theorem read (h : Layout b) (j : J) (p : Port) :
    X.readValue (fetch j p) = data b X j p := by
  have r := e.ok.valueAgreement (r:=fetch j p) (by rfl)
  rw [e.source h] at r
  exact r.trans (e.computed j p)

theorem word (h : Layout b) (j : J) (w : W) :
    sink X j (.x w) = X.readValue (load j (.x w)) :=
  (e.read h j (.out (.x w))).trans (e.read h j (.tile w))

-- Recover the actual reads-from edges, not merely their projections.
omit e in
theorem actual {r w : Node} (ne : r ≠ w) (rf : (down X).readsFrom r = w) :
    X.readsFrom (embed r) = embed w := by
  unfold down at rf
  cases t : X.readsFrom (embed r) <;> simp [t] at rf <;> first | contradiction | exact congrArg embed rf

theorem loadSource (j : J) (u : Use) :
    X.readsFrom (load j u) = embed (.dense (.put j u.col)) :=
  actual (by intro eq;cases eq) (e.joint.current j u).1

#assert_proof_axioms source
#assert_proof_axioms word
end Run
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final
