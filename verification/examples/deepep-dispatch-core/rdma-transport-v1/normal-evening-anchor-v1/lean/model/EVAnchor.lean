import AMJoinFinanced

/-! Equality of two independently obtained least augmented executions.
The theorem is about a fixed trace, input, clock, source graph and posting.
It asserts neither uniqueness of an arbitrary Whole nor uniqueness of payments. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H J : Checks p → z.source.g.E}
    {Y Z : Execution (Carrier z p) Nat}

private theorem extensional {α : Type} {x y : Execution α Nat}
    (rf : x.readsFrom = y.readsFrom) (rv : x.readValue = y.readValue)
    (co : x.coherence = y.coherence) (path : ∀ i j, x.cause i j ↔ y.cause i j) :
    x = y := by
  have ce : x.cause = y.cause := funext fun i => funext fun j => propext (path i j)
  cases x
  cases y
  cases rf
  cases rv
  cases co
  cases ce
  rfl

theorem only (a : BasisGraph z p H Y) (b : BasisGraph z p J Z) :
    H = J ∧ Y = Z := by
  have alignment : J = H := a.unique J b.binds
  subst J
  obtain ⟨_,forward,rf,rv,co⟩ := a.lower _ _ b.run b.actual
  have backward := (b.lower _ _ a.run a.actual).2.1
  exact ⟨rfl,extensional rf rv co fun i j => ⟨forward i j,backward i j⟩⟩

/-- Move a separately established observation only after proving equality of
both the writer function and the entire event-graph execution. -/
theorem attach (a : Recorded z p H Y) (b : BasisGraph z p J Z)
    (P : (Checks p → z.source.g.E) → Execution (Carrier z p) Nat → Prop)
    (observed : P J Z) : P H Y := by
  obtain ⟨rfl,rfl⟩ := only a.toBasisGraph b
  exact observed

#assert_proof_axioms only
#assert_proof_axioms attach
#print axioms only
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
