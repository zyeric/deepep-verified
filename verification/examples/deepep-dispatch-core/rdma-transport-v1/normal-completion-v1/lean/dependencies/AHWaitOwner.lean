import AHVisit

/-! Even for a run with a nonendpoint sample, a fullWait on a hit
finishes the very operation that issued on that same ticket. No local
owner update for either source may interleave with this interval. -/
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

variable {ts : Times} {batch : Batch}

theorem phaseAt (copy : u.event d r i = some (.copyToNvl s q slot)) :
    ∃ b : Batch, (u.owner d r (i+1)).phase = .waitCopy b ∧ b.source = s ∧ b.ordinal = q := by
  have h := u.emitted copy
  generalize u.owner d r i = before, u.owner d r (i+1) = after at *
  generalize eq : Event.copyToNvl _ _ _ = act at h
  cases h with
  | @copy b ph _ =>
    obtain ⟨src,ord,_⟩ := Event.copyToNvl.inj eq
    exact ⟨_,rfl,src.symm,ord.symm⟩
  | _ => contradiction

theorem mustWait (active : (u.owner d r i).phase = .waitCopy batch)
    (seen : u.event d r i = some e) : e = .fullWait batch.source batch.ordinal := by
  have h := u.emitted seen
  generalize u.owner d r i = before, u.owner d r (i+1) = after at *
  cases h with
  | waited phase =>
    obtain rfl := N9.ForwarderBatch.Phase.waitCopy.inj (phase.symm.trans active)
    rfl
  | outer ph | readNvlHead ph | room ph | poll ph | inspect ph | skip ph | copy ph => rw [ph] at active; contradiction
  | report ph | publish ph | retire ph => rw [ph] at active; contradiction

theorem heldUntil (copy : u.event d r i = some (.copyToNvl s q slot))
    (wait : u.event d r j = some (.fullWait s q)) (lo : i < k) (hi : k ≤ j) :
    u.owner d r k = u.owner d r (i+1) ∧ (k < j → u.event d r k = none) := by
  obtain ⟨b,ph,src,ord⟩ := phaseAt copy
  have none (m : Nat) (earlier : m < j) (eq : u.owner d r m = u.owner d r (i+1)) :
      u.event d r m = none := by
    cases step : u.event d r m with
    | none => rfl
    | some act =>
      have force := mustWait (by rw [eq]; exact ph : (u.owner d r m).phase = .waitCopy b) step
      rw [src,ord] at force
      rw [force] at step
      exact False.elim (Nat.ne_of_lt earlier
        (once (frontier u d s r _) (waited step) (waited wait)))
  have base : i+1 ≤ k := lo
  have eq : u.owner d r k = u.owner d r (i+1) := by
    clear lo
    induction base with
    | refl => rfl
    | @step m _ ih =>
      have h := ih (by omega)
      exact (u.ignored (none m hi h)).trans h
  exact ⟨eq,fun lt => none k lt eq⟩

theorem Visit.matched (x : Visit u d s r q ts) (pair : ts.copy = some (i,slot)) :
    ts.inspect < i ∧ i < ts.done ∧
    u.event d r i = some (.copyToNvl s q slot) ∧
    u.event d r ts.done = some (.fullWait s q) ∧ u.site ts.done = .waitCopy d r ∧
    slot = (u.owner d r i).nvlTail % 4 ∧
    (u.owner d r ts.done).nvlTail = (u.owner d r i).nvlTail + 1 ∧
    (∀ k, i < k → k ≤ ts.done → u.owner d r k = u.owner d r (i+1)) ∧
    ∀ k, i < k → k < ts.done → u.event d r k = none := by
  have br := x.branch
  split at br
  · obtain ⟨z,b,pos,lo,hi,copy,wait,site⟩ := br
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pair.symm.trans pos))
    have bound := selected copy.1
    have kept := heldUntil copy.1 wait.1 hi (Nat.le_refl _)
    refine ⟨lo,hi,copy.1,wait.1,site,bound.2.2.1,?_,fun _ a b => (heldUntil copy.1 wait.1 a b).1,
      fun _ a b => (heldUntil copy.1 wait.1 a (Nat.le_of_lt b)).2 b⟩
    rw [kept.1]; exact bound.2.2.2
  rw [br.1] at pair
  contradiction

#assert_proof_axioms heldUntil
#assert_proof_axioms Visit.matched
end NativeUse
end Q1.Progress.CreditBridge.Lift
