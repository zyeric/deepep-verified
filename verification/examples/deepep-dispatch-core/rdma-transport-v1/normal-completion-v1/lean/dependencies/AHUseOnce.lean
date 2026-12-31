import AHStableVotes

/-! A raw N9 event in the B trace advances the corresponding frontier.
A projection allowing Change.same alone would not justify this converse.
Skip and fullWait both advance safe, only the latter is a completed hit. -/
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

namespace NativeUse
open N9.ForwarderBatch (Batch Event)
open ForwardCredit (view View Change Use)
open Extra.Fifo (Cross once)
variable {v' : Run a} {e : Event} {knd : Use} {slot mask : Nat}

def atUse (u : Run a) (d : D) (s : S) (r : R) (knd : Use) (i : Nat) :=
  (atRow u d s r i).frontier knd

theorem frontier (u : Run a) (d : D) (s : S) (r : R) (knd : Use) :
    ∀ i j, i ≤ j → atUse u d s r knd i ≤ atUse u d s r knd j := by
  intro i j le
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    unfold atUse
    rcases change u d s r j with same | ⟨_,_,next⟩
    · rw [same]; exact Nat.le_refl _
    generalize atRow u d s r j = p, atRow u d s r (j+1) = w at *
    cases next with
    | same => exact Nat.le_refl _
    | inspect ph | skip ph | copy ph | wait ph | report ph | retire ph =>
      cases knd <;> simp [View.frontier,View.inspected,View.copied,ph]

theorem inspection (seen : u.event d r i = some (.inspect s q slot mask)) :
    Cross (atUse u d s r .metadata) i q ∧ slot = q%4 ∧ mask = (a.cfg d r).mask s q := by
  have h := u.emitted seen
  change ((view s (u.owner d r i)).inspected ≤ q ∧
    q < (view s (u.owner d r (i+1))).inspected) ∧ _ ∧ _
  generalize u.owner d r i = before, u.owner d r (i+1) = after at *
  generalize eq : Event.inspect _ _ _ _ = act at h
  cases h with
  | @inspect b ph _ =>
    obtain ⟨src,ord,sl,ma⟩ := Event.inspect.inj eq
    simp [view,View.inspected,N9.ForwarderBatch.State.inspected,ph,src,ord,sl,ma]
    rfl
  | _ => contradiction

theorem selected (seen : u.event d r i = some (.copyToNvl s q slot)) :
    Cross (atUse u d s r .copy) i q ∧ (a.cfg d r).routed s q = true ∧
    slot = (u.owner d r i).nvlTail % 4 ∧
    (u.owner d r (i+1)).nvlTail = (u.owner d r i).nvlTail + 1 := by
  have h := u.emitted seen
  change ((view s (u.owner d r i)).copied ≤ q ∧
    q < (view s (u.owner d r (i+1))).copied) ∧ _ ∧ _ ∧ _
  generalize u.owner d r i = before, u.owner d r (i+1) = after at *
  generalize eq : Event.copyToNvl _ _ _ = act at h
  cases h with
  | @copy b ph on =>
    obtain ⟨src,ord,sl⟩ := Event.copyToNvl.inj eq
    simp [view,View.copied,N9.ForwarderBatch.State.selected,Batch.select,ph,src,ord,sl,on]
    rfl
  | _ => contradiction

theorem waited (seen : u.event d r i = some (.fullWait s q)) :
    Cross (atUse u d s r .wait) i q := by
  have h := u.emitted seen
  change (view s (u.owner d r i)).safe ≤ q ∧ q < (view s (u.owner d r (i+1))).safe
  generalize u.owner d r i = before, u.owner d r (i+1) = after at *
  generalize eq : Event.fullWait _ _ = act at h
  cases h with
  | @waited b ph =>
    obtain ⟨src,ord⟩ := Event.fullWait.inj eq
    simp [view,Batch.next,ph,src,ord]
  | _ => contradiction

theorem skipped (seen : u.event d r i = some (.skip s q)) :
    Cross (atUse u d s r .wait) i q ∧ (a.cfg d r).routed s q = false := by
  have h := u.emitted seen
  change ((view s (u.owner d r i)).safe ≤ q ∧ q < (view s (u.owner d r (i+1))).safe) ∧ _
  generalize u.owner d r i = before, u.owner d r (i+1) = after at *
  generalize eq : Event.skip _ _ = act at h
  cases h with
  | @skip b ph off =>
    obtain ⟨src,ord⟩ := Event.skip.inj eq
    simp [view,Batch.next,ph,src,ord,off]
  | _ => contradiction

#assert_proof_axioms frontier
#assert_proof_axioms inspection
#assert_proof_axioms selected
#assert_proof_axioms waited
#assert_proof_axioms skipped
end NativeUse
end Q1.Progress.CreditBridge.Lift
