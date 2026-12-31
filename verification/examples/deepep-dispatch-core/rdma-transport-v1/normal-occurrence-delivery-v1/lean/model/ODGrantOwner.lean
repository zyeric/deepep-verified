import ODWorkerDrive
import ODWorkerPhysical

namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Grant
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

def cellOf (k : Site) : Cell :=
  match k.worker with
  | some w => .instruction w
  | none =>
    match k with
    | .deliver e s => .deliver e s
    | .apply e s => .applyCredit e s
    | .waitCopy e r => .fullWait e r
    | .finishRead e r => .returned e r
    | _ => .instruction (.scan 0)

def owner (c : D) (k : Site) : Actor := (c, Physical.ofCell (cellOf k))

theorem seekWorker {A : Input} {x : World} {w : Worker} {xs : List Site}
    (live : seek A x w xs ≠ .idle) : (seek A x w xs).worker = some w := by
  induction xs with
  | nil => exact (live rfl).elim
  | cons k rest ih =>
    by_cases yes : belongs A x w k = true
    · rw [seek,ite_eq_left yes]
      exact (belongs_iff.mp yes).1
    · rw [seek,ite_eq_right yes] at live ⊢
      exact ih live

theorem instructionCell {k : Site} {w : Worker} (key : k.worker = some w) :
    cellOf k = .instruction w := by
  cases k <;> simp [Site.worker] at key <;> subst w <;> rfl

theorem resolved {A : Input} {x : World} {z : Cell}
    (live : resolve A x z ≠ .idle) : cellOf (resolve A x z) = z := by
  cases z with
  | instruction w =>
    change cellOf (seek A x w (roster A)) = _
    exact instructionCell (seekWorker (A := A) (x := x) (w := w) (xs := roster A) live)
  | deliver | applyCredit | fullWait | returned => rfl

theorem owned {a : Actor} {A : Input} {x : World} {z : Cell} {k : Site}
    (mem : z ∈ phases a.1 a.2) (neq : k ≠ .idle) (eq : resolve A x z = k) :
    owner a.1 k = a := by
  subst k
  rw [owner,resolved neq,Physical.phaseOwner mem]

theorem phasesPos (c : D) (r : Role) : 0 < (phases c r).length := by
  cases r <;> decide +revert +kernel

theorem slotMem (d : Dispatch) (a : Actor) (i : Nat) :
    slot d a i ∈ phases a.1 a.2 := by
  have lt := Nat.mod_lt (pc d a i) (phasesPos a.1 a.2)
  rw [slot,cycle,List.getElem?_eq_getElem lt]
  exact List.getElem_mem lt

variable {B : Launch} {v : Pair.Trace B} {d : Dispatch} {i n : Nat}
  {c : D} {k : Site} {a b : Actor}

theorem granted (f : Follows v d) (neq : k ≠ .idle) (hit : (v.offer i).channel = c ∧ (v.offer i).offer.site = k) :
    d i = some (owner c k) := by
  have eq : select B (v.state i) d i = (c,k) := (f i).symm.trans (Prod.ext hit.1 hit.2)
  unfold select at eq
  cases tag : d i with
  | none =>
    rw [tag] at eq
    exact (neq (congrArg Prod.snd eq).symm).elim
  | some actor =>
    rw [tag] at eq
    have ec : actor.1 = c := congrArg Prod.fst eq
    have same : resolve (B.slice actor.1) (v.state i actor.1) (slot d actor i) = k :=
      congrArg Prod.snd eq
    rw [← ec,owned (a := actor) (slotMem d actor i) neq same]

#assert_proof_axioms seekWorker
#assert_proof_axioms instructionCell
#assert_proof_axioms resolved
#assert_proof_axioms owned
#assert_proof_axioms phasesPos
#assert_proof_axioms slotMem
#assert_proof_axioms granted
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew.Grant
