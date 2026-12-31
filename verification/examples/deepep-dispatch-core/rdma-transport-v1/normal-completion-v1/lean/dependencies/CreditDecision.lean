import AHMinReplace

/-! Entry point. An execution of the five-ticket Launch separates
the source of the decisive report from the credit actually delivered.
A successful completion preserves the same verdict and receipt. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Three
open Trial (five input)
open NativeVote (Receipt CompleteReceipt Row)
variable {baseRun v' : Run input} {origin poll charge : Nat}
def NoSubstitute (u : Run input) (n : Nat) (c : D) :=
  ∀ v fs, Coupled u c 0 (n+15) v fs →
    ∀ t xs, Segment input c 0 v t xs →
      (t.input 0).book.cell.sample = (board u 0 (n+16)).sample (activeLane 0) →
        labels 0 xs ≠ [] ∧ ∀ row value, labels 0 xs ≠ [.head row value]

theorem boundary (p : PassAt baseRun n) (c : D) :
    Exact baseRun c 0 (n+15) ∧ NoSubstitute baseRun n c ∧ Breaks baseRun 0 (n+15) ∧
    raw baseRun 0 0 7 (n+15) = 3 ∧
    At (issued baseRun 0 0) (n+16) 3 ∧ (∀ k, report baseRun 0 0 7 k ≠ 3) :=
  ⟨(p.broken.sharp c _).mpr (Nat.le_refl _),
   fun _ _ old _ _ steps => p.noSubstitute old steps,p.broken,p.effective,p.rise,p.absent⟩

theorem witnessed :
    ∃ n, PassAt (driven n) n ∧
      ∀ u : Run input, Same (driven n) u (n+17) →
        (∀ c, Exact u c 0 (n+15) ∧ NoSubstitute u n c ∧ ¬Exact u c 0 (n+16)) ∧
        (FreshAfter u (n+17) → ∀ m, Complete input (u.cut m) → ∃ i h, Miss u 0 n m i h) := by
  obtain ⟨n,pass,all⟩ := exampleOnAny
  refine ⟨n,pass,fun u same => ⟨fun c => ?_,all u same⟩⟩
  obtain ⟨old,reject,bad,_⟩ := boundary (pass.transfer same) c
  exact ⟨old,reject,fun fit => (by have := (bad.sharp c (n+16)).mp fit; omega)⟩

#assert_proof_axioms boundary
#assert_proof_axioms witnessed
#print axioms witnessed
end Three
end Q1.Progress.CreditBridge.Lift
