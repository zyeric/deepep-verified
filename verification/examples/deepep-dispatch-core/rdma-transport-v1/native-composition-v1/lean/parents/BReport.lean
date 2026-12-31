import BVisits

namespace Q1.Progress.Native
open N9.ForwarderBatch (Inputs State Step BatchBounds reached_invariant)
open ForwardCredit (view Change)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {q i j k n m : Nat}

theorem checked {cfg : Inputs} {x y : State} {slot mask : Nat}
    (prev : N9.ForwarderBatch.Reached cfg x)
    (e : Step cfg x (.inspect s q slot mask) y) : q < x.rdmaTail s := by
  cases e with
  | @inspect b phase lt =>
    have h : BatchBounds x b 0 := by
      simpa only [State.batchBounds,phase] using (reached_invariant prev).bounds
    exact Nat.lt_of_lt_of_le lt h.fromTail

theorem Inspects.live (read : Inspects u d r s i q) :
    ((u.state i).wire d s).applied ≤ q ∧ q < (u.state i).tails d s ∧
    (u.state i).tails d s ≤ ((u.state i).wire d s).applied + 4 ∧ q < a.total d s := by
  have good := (u.sound i).endp d r
  have seen := checked good.reached (u.emitted read.2.2)
  have lt := Nat.lt_of_lt_of_le seen (good.within s)
  obtain ⟨h,l,b,_,_,f,g,_,t⟩ := chain (u.reached i) d r s
  have eq : (view s ((u.state i).endp d r).owner).safe = q := read.1
  rw [eq] at b
  exact ⟨Nat.le_trans h (Nat.le_trans l b),lt,Nat.le_trans f (Nat.le_trans g t),
    Nat.lt_of_lt_of_le lt ((u.sound i).tailBound d s)⟩

theorem copySlot {cfg : Inputs} {x y : State} {slot : Nat}
    (e : Step cfg x (.copyToNvl s q slot) y) :
    slot = x.nvlTail % cfg.nvlCapacity ∧ y.nvlTail = x.nvlTail+1 := by
  cases e
  exact ⟨rfl,rfl⟩

theorem Copies.slot (copy : Copies u d r s j q) :
    let z := (u.owner d r j).nvlTail
    u.event d r j = some (.copyToNvl s q (z%4)) ∧ (u.owner d r (j+1)).nvlTail = z+1 ∧
      z = ForwardCredit.Nvl.count (a.cfg d r) 0 (u.owner d r j) +
          ForwardCredit.Nvl.count (a.cfg d r) 1 (u.owner d r j) := by
  obtain ⟨slot,e⟩ := copy.2.2
  obtain ⟨eq,next⟩ := copySlot (u.emitted e)
  rw [eq] at e
  exact ⟨e,next,(nvl (u.reached j) d r).2.2.2.2.2⟩

theorem stableAtStore {cfg : Inputs} {v w : ForwardCredit.View} {loc}
    (delta : Change cfg s v (.batchStore loc m) w) : w.safe = v.safe := by
  cases delta <;> rfl

theorem storeBound (store : u.Stores d r s i m) : m ≤ (point u d r s i).safe := by
  have pair : emit a (u.state i) (u.offer i) d r =
      some (.batchStore ((a.cfg d r).owner.report s) m) := store
  have same : (point u d r s (i+1)).safe = (point u d r s i).safe :=
    stableAtStore (transition (u.reached i) (u.step i) pair s)
  have high : ((u.cut (i+1)).port d r).report s ≤ (point u d r s (i+1)).safe :=
    (chain (u.reached (i+1)) d r s).2.2.1
  rw [(u.storeProperties s m store).2.2.1,same] at high
  exact high

theorem doneBefore (cold : u.state 0 = World.initial a) (store : u.Stores d r s i m)
    (lt : q < m) : Covered u d r s i q :=
  (cursor u cold d r s i).finished q (Nat.lt_of_lt_of_le lt (storeBound store))

theorem beforeReport (cold : u.state 0 = World.initial a)
    (lt : q < ((u.cut n).port d r).report s) :
    ∃ h, h < n ∧ u.Stores d r s h (((u.cut n).port d r).report s) ∧ Covered u d r s h q := by
  obtain ⟨h,before,store⟩ := u.written cold d r n s (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  exact ⟨h,before,store,doneBefore cold store lt⟩

theorem maskOf {t : Nat} (hit : t ∈ a.tokens d s) (r : R) :
    (a.cfg d r).mask s (a.ticket d s t) = a.flags s d t := by
  have bound := a.ticket_lt hit
  unfold Input.total at bound
  simp [Inputs.mask,Input.cfg,Input.records,List.getElem?_eq_getElem bound]
  exact congrArg (a.flags s d) (a.lookup hit)

#assert_proof_axioms checked
#assert_proof_axioms Inspects.live
#assert_proof_axioms copySlot
#assert_proof_axioms Copies.slot
#assert_proof_axioms stableAtStore
#assert_proof_axioms storeBound
#assert_proof_axioms doneBefore
#assert_proof_axioms beforeReport
#assert_proof_axioms maskOf
end Q1.Progress.Native
