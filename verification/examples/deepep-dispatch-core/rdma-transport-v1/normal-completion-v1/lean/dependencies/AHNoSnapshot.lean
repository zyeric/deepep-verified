import CreditTimeline

/-! A sharp obstruction independent of the choice of segmentation.
At the exceptional admission even the cache value at the endpoint
cannot be shared with *any* F2 run of the specified column. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


theorem observedThreshold {w : W} {cf : List Frame} (ok : ForwardCredit.Valid g)
    (path : ForwardCredit.Run g x cf) (positive : 0 < x.observed w) : g.chunk ≤ x.observed w := by
  obtain ⟨bill,l,m,j,origin⟩ := ForwardCredit.origin ok path positive
  have rise := ((History.valid ok.positive (ForwardCredit.history ok (path.before_at m))).saved
    bill origin.fromIssue).advances
  rw [origin.pre,origin.post] at rise
  have edge := path.edge_at l
  rw [origin.commit] at edge
  have enough := (ForwardCredit.advanced ok edge rise).2.2.2
  change g.chunk ≤ (x.cache w).payment.amount
  rw [origin.amount,origin.post]
  exact Nat.le_trans (Nat.le_add_left _ _) enough

namespace Underpay
open Trial (actual input)
theorem noSnapshot :
    ∃ i, Same actual (run i) i ∧ HistorySafe (run i) (i+1) ∧
      World.Reach input ((run i).state (i+1)) ∧
      Pack (run i) 0 4 i ∧ Authority (run i) 0 0 4 i 0 ∧ Breaks (run i) 0 i ∧
      observed (run i) 0 0 w (i+1) = 1 ∧
      (∀ c t fs, Prefix (link input c 0) (input.policy 0) t fs →
        (t.input 0).observed w ≠ observed (run i) 0 0 w (i+1) ∧
          ¬ Snapshot 0 ((run i).state (i+1)) t) := by
  obtain ⟨i,same,_,sample,pack,auth,_,gap⟩ := impossible
  have one := sample.2.2.2.2
  refine ⟨i,same,safe _ rfl _,(run i).reached _,pack,auth,gap,one,?_⟩
  intro c t fs path
  have bad : (t.input 0).observed w ≠ observed (run i) 0 0 w (i+1) := by
    rw [one]
    intro eq
    have bound := observedThreshold (w := w) (valid input c 0 0)
      (InFlight.Product.project path 0).2 (by rw [eq]; decide)
    rw [eq] at bound
    exact (by decide : ¬2 ≤ 1) bound
  exact ⟨bad,fun h => bad ((h.sources 0).cache w)⟩
end Underpay

#assert_proof_axioms observedThreshold
#assert_proof_axioms Underpay.noSnapshot
#print axioms Underpay.noSnapshot
end Q1.Progress.CreditBridge.Lift
