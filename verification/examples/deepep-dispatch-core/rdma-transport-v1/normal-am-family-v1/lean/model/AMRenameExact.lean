import AMRenameSteps
import AMGateWitness

/-! A single clock predicate on the issues suffices for both event
carriers. No graph validity or clock admissibility is needed to
transport the definitions of these executions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
open _root_.W2.Stream (Posting Event Issue)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p q : Posting v}
    {i i' : Event p} {j j' : Event q}

theorem Rel.robust (a : Rel p q i j) (b : Rel p q i' j') (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (done : v.Finished n) (C : (Issue v → Nat) → Prop) :
    RobustFor u cold p C i i' ↔ RobustFor u cold q C j j' := by
  constructor
  · intro all t ok
    rw [← a.rank u cold done t,← b.rank u cold done t]
    exact all t ok
  intro all t ok
  rw [a.rank u cold done t,b.rank u cold done t]
  exact all t ok

theorem Rel.aug (a : Rel p q i j) (b : Rel p q i' j')
    (z : Supplied u fit h done) (C : (Issue v → Nat) → Prop) :
    Aug z p C i i' ↔ Aug z q C j j' :=
  or_congr (a.steps b u h.cold done)
    (and_congr (a.sends b z.source) (a.robust b u h.cold done C))

theorem Rel.greatestCause (a : Rel p q i j) (b : Rel p q i' j')
    (z : Supplied u fit h done) (C : (Issue v → Nat) → Prop) :
    (greatest z p C).cause i i' ↔ (greatest z q C).cause j j' :=
  a.chain b h.cold done (R := Aug z p C) (T := Aug z q C)
    (fun _ _ _ _ x y => x.aug y z C)

theorem Rel.exactCause (a : Rel p q i j) (b : Rel p q i' j') (z : Supplied u fit h done) :
    (exactDevice z p).cause i i' ↔ (exactDevice z q).cause j j' :=
  a.greatestCause b z (fun _ => False)

theorem Rel.greatestRF (a : Rel p q i j) (z : Supplied u fit h done)
    (C : (Issue v → Nat) → Prop) :
    Rel p q ((greatest z p C).readsFrom i) ((greatest z q C).readsFrom j) :=
  a.source u h.cold done

theorem Rel.greatestValue (a : Rel p q i j) (z : Supplied u fit h done)
    (C : (Issue v → Nat) → Prop) :
    (greatest z p C).readValue i = (greatest z q C).readValue j :=
  (a.source u h.cold done).payload u h.cold done

theorem Rel.greatestCo (a : Rel p q i j) (b : Rel p q i' j')
    (z : Supplied u fit h done) (C : (Issue v → Nat) → Prop) :
    (greatest z p C).coherence i i' ↔ (greatest z q C).coherence j j' :=
  a.coherence b u h.cold done

#assert_proof_axioms Rel.robust
#assert_proof_axioms Rel.aug
#assert_proof_axioms Rel.greatestCause
#assert_proof_axioms Rel.exactCause
#assert_proof_axioms Rel.greatestRF
#assert_proof_axioms Rel.greatestValue
#assert_proof_axioms Rel.greatestCo
#print axioms Rel.greatestCause
#print axioms Rel.exactCause
end Q1.Progress.Output.Dispatch.Late.Night.AM.Shift
