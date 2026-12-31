import PulsePayload
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph

def Shape.Unblocked (s : Shape) :=
  ∀ k : Fin s.m, 0 < s.upper k → s.grant k < s.upper k

instance (s : Shape) : Decidable s.Unblocked := by unfold Shape.Unblocked;infer_instance

theorem allEqual {s : Shape} (h : s.Valid) (free : s.Unblocked)
    (x old : Body) {a} (p : s.paid a) (k : Nat) :
    s.choice a k ↔ ∃ X, s.FitsRun x old X ∧ X.readsFrom (.see a) = .post k := by
  rw [← (h.spectrum x old).2.1 a p k]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,rfl,free ⟨k,b⟩ p.1⟩
  · exact fun e => ⟨e.1,e.2.1⟩

namespace Blocked

-- Synthetic four-slot execution. First consumer takes four tickets.
-- Empty scan 2 must refresh. Scan 3 consumes the retained credit,
-- wrapping to slots 0 and 1. No timestamps are taken from hardware.
def hit (j : Nat) : Hit :=
  let first := j < 4
  let tag := 0x3f001080+j
  ⟨if first then j/2 else 3,if first then 4 else 6,if first then 1 else 3,
   if first then 0 else 4,if first then 6 else 12,if first then 0 else 4,
   j,j,1,List.replicate 4 (0,0),tag,tag,j%2,(j+1)%2,
   if j=3 then 10 else if j=5 then 9 else 0⟩

def q : Shape := ⟨0,0,[⟨2,0,0,1,2,0⟩,⟨4,0,0,3,4,5⟩,
    ⟨4,4,2,7,8,0⟩,⟨6,4,2,9,10,11⟩],(List.range 6).map hit⟩

theorem valid : q.Valid where
  scans := by decide +kernel
  hits := by decide +kernel

theorem blocked (x old : Body) :
    q.choice 4 1 ∧ q.choice 4 2 ∧ ¬q.Unblocked ∧
    (∃ X, q.FitsRun x old X) ∧
    ∀ X, q.FitsRun x old X →
      X.readsFrom (.see 4) = .post 1 ∧ X.readsFrom (.see 4) ≠ .post 2 ∧
      q.Safe x old X ∧ ∀ v c, X.cause (.load 0 v) (.put 4 c) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    (valid.spectrum x old).2.2.1,?_⟩
  intro X path
  obtain ⟨k,e,rf,_⟩ := valid.possible path (show q.paid 4 by decide +kernel)
  have unique : ∀ i : Fin q.m, q.eligible 4 i → i.val = 1 := by decide +kernel
  have eq : k = 1 := unique ⟨k,e.1⟩ e
  rw [rf,eq]
  exact ⟨rfl,by simp,valid.safe path,fun v c =>
    valid.protect path 0 4 (by decide) (by decide) (by decide +kernel) v c⟩

#assert_proof_axioms blocked
end Blocked
#assert_proof_axioms allEqual
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
