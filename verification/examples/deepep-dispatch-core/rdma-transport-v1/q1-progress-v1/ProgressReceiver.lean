import ProgressControls

/-! Why the NVL acquire premise matters. The negative fragment follows
the source's != and signed difference, outside the strengthened machine. -/
namespace Q1.Progress.Cases.Receiver

def packet := walk left filled (.deliver 0 0 :: List.replicate 6 (.run 0 0))

def partialRead := walk left packet
  [.waitCopy 0 0,.run 0 0,.run 0 0,.waitCopy 0 0,.run 0 0,.run 0 0,
   .receive 0 0,.finishRead 0 0]

def old : Attempt := ⟨.receive 0 0,fun _ => some 0⟩

theorem gap :
    World.Reach left partialRead ∧
    (partialRead.ports 0 0).done = 2 ∧ (partialRead.ports 0 0).tail = 2 ∧
    (partialRead.ports 0 0).done < left.rows 0 0 ∧
    partialRead.asks left 0 old.site = some (.nvlTail 0 0) ∧
    partialRead.values left old (.nvlTail 0 0) 0 = 2 := by
  exact ⟨walk.reach (walk.reach contention.1 _) _,by decide +kernel⟩

/-- One resampling/check attempt or one receive loop body. If a
regressing acquire returned 0 after head 2, the negative signed trip
count causes no copies. The unequal indices then prevent another load.
Only the two counters relevant to that branch are retained. -/
def weaker (next : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 = p.2 then (p.1,next) else
    let count := (p.2 : Int) - p.1
    (p.1 + count.toNat,p.2)

/-- Later loads could all see the latest value 8. None is executed. -/
theorem stuck (later : List Nat) :
    let h := (partialRead.ports 0 0).done
    let start := weaker 0 (h,h)
    start = (2,0) ∧ later.foldl (fun p n => weaker n p) start = (2,0) ∧
      2 < left.rows 0 0 := by
  have loop : later.foldl (fun p n => weaker n p) (2,0) = (2,0) := by
    induction later with
    | nil => rfl
    | cons first rest ih =>
      rw [List.foldl_cons,show weaker first (2,0) = (2,0) from rfl]
      exact ih
  simp only [gap.2.1,show weaker 0 (2,2) = (2,0) from rfl]
  exact ⟨trivial,loop,by decide +kernel⟩

#assert_proof_axioms gap
#assert_proof_axioms stuck
end Q1.Progress.Cases.Receiver
