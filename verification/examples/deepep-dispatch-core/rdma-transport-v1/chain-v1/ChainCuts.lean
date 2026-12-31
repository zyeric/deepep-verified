import ChainHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

namespace Channel
variable (a : Channel)
def selectedAt (r : Reader) (j : (a.queue r).I) := (a.path r).pos a.p r j
def stamp (r : Reader) (j : (a.queue r).I) :=
  let x := a.selectedAt r j
  a.rx r x.1 x.2
def lastRead (r : Reader) (j : (a.queue r).I) := (a.stamp r j).inspect+1
def full (r : Reader) (j : (a.queue r).I) := (a.stamp r j).inspect+2
def paid (r : Reader) (j : (a.queue r).I) := (a.stamp r j).report

-- Sufficient space in a constructed logical order, not a latency assumption.
def spacing (r : Reader) :=
  ∀ j : (a.queue r).I, a.full r j < a.paid r j ∧
    ∀ h : j.val+1 < (a.queue r).n, a.full r j < a.lastRead r ⟨j.val+1,h⟩
instance (r : Reader) : Decidable (a.spacing r) := by unfold spacing;infer_instance

def bind (r : Reader) :=
  (a.path r).binds a.p r ∧ (∀ b ∈ (a.path r).log, a.batchMark r b) ∧ a.spacing r
instance (r : Reader) : Decidable (a.bind r) := by unfold bind;infer_instance

theorem assemble (hc : a.capacity > 0) (hp : a.chunk > 0)
    (samples : ∀ r, (a.path r).out.check)
    (lines : ∀ r, a.bind r) (fwd : ∀ s, a.forward s) (ctrl : ∀ s, a.History s) : a.Valid :=
  ⟨hc,hp,fun r => ⟨samples r,(lines r).1⟩,fun r => (lines r).2.1,fwd,ctrl⟩

theorem Valid.exact (h : a.Valid) (r : Reader) (s : D) (i : a.T s) :
    ∃ b ∈ (a.path r).log, b.s=s ∧ b.lo ≤ i.val ∧ i.val < b.hi ∧
      (a.rx r s i).upper=b.upper ∧ (a.rx r s i).report=(a.rx r s b.lo).report := by
  obtain ⟨b,hb,src,lo,hi,_⟩ := (h.route r).scanFor s i i.isLt
  subst s
  exact ⟨b,hb,rfl,lo,hi,h.marks r b hb _ (by simp [List.mem_range'];exact ⟨i.val-b.lo,by omega,by omega⟩)⟩
#assert_proof_axioms Valid.exact
end Channel
end CommVerify.DeepEP.Normal.Chain
