import ProgressPressure

namespace Q1.Progress.Cases.Pressure
open Drop
open N9.CoordinatorWindow.Projected (activeLane)

def paused := walk a (World.initial a) [.scan 0,.scan 0]
theorem pauseReach : World.Reach a paused := walk.reach .initial _
def other := run pauseReach (.scan 0)
theorem parked : Missing other (.scan 0) := noScan pauseReach _ rfl

theorem held (i) : (other.state i).scan 0 = paused.scan 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [other.next]
    simp only [World.advance,ite_eq_right (parked.absent i),ih]

structure ReadyPass (x : World) : Prop where
  reach : World.Reach a x
  saved : x.scan 0 = paused.scan 0
  live : ∀ r, (x.ports 0 r).retired = false
  now : ∀ r s, (x.ports 0 r).report s = if s = 0 then 4 else 0
  enabled : Ready a (x.cut a) (.issue 0 0)

/-- Pause only this scan after it saw zero from the first reader.
All eight readers can catch up in this very run, with that zero retained. -/
theorem oldMinimum : ∃ i, ReadyPass (other.state i) := by
  obtain ⟨n,_,off⟩ := parked.except
  let x := other.state n
  have silent : Off x (.scan 0) := off
  have issued : (x.scan 0).issued 0 = 0 := by unfold x; rw [held]; rfl
  have v := other.sound n
  obtain ⟨_,_,pub⟩ := filled v silent rfl rfl rfl issued
  have pending : x.tails 0 0 < a.total 0 0 := by
    unfold x; rw [pub,counts.1]; decide
  have catchUp (r s) := reports v silent r rfl rfl s
  have exactHeads (r s) : (x.ports 0 r).report s = if s = 0 then 4 else 0 := by
    unfold x; rw [catchUp]
    rcases two s with rfl | rfl
    · exact pub
    · exact Nat.eq_zero_of_le_zero (Nat.le_trans (v.tailBound 0 1) (Nat.le_of_eq counts.2.2.1))
  refine ⟨n,other.reached n,held n,(waitingLive v.project pending).2,exactHeads,
    pending,?_,fun r => catchUp r 0⟩
  change (x.scan 0).issued 0 + 2 ≤ x.tails 0 0
  rw [issued,show x.tails 0 0 = 4 from pub]
  decide

/-- Only retire flags and reports can affect the replay of this scan. -/
def flat : Ports := fun _ => ⟨fun s => if s = 0 then 4 else 0,0,false,0,0,0⟩

def spins : Nat → Scanner → Scanner
  | 0, b => b
  | i+1, b => spins i (b.tick flat (latest flat))

theorem sameRead (p : Ports) (live : ∀ r, (p r).retired = false)
    (head : ∀ r s, (p r).report s = if s = 0 then 4 else 0) (b : Scanner) :
    b.tick p (latest p) = b.tick flat (latest flat) := by
  simp only [Scanner.tick]
  split
  · rfl
  split
  · split <;> simp [flat,Scanner.visit,Scanner.observe,latest,head,live]
  · rfl

theorem inWorld (x : World) (live : ∀ r, (x.ports 0 r).retired = false)
    (head : ∀ r s, (x.ports 0 r).report s = if s = 0 then 4 else 0) (i : Nat) :
    let y := walk a x (List.replicate i (.scan 0))
    y.scan 0 = spins i (x.scan 0) ∧ y.heads 0 0 = x.heads 0 0 := by
  induction i generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    let y := x.advance a (.scan 0) (current (x.cut a))
    have ports : y.ports 0 = x.ports 0 := rfl
    have scan : y.scan 0 = (x.scan 0).tick flat (latest flat) := by
      simp only [y,World.advance,ite_true,scanCurrent]
      exact sameRead _ live head _
    have inv := ih y (ports.symm ▸ live) (ports.symm ▸ head)
    have credit : y.heads 0 0 = x.heads 0 0 := by
      simp only [y,World.advance,World.heads,Wire.applied_credit]; rfl
    rw [credit,scan] at inv
    rw [List.replicate_succ]
    exact inv

theorem delayed :
    (paused.scan 0).cursor = 1 ∧ (paused.scan 0).sample (activeLane 0) = some 0 ∧
    (spins 15 (paused.scan 0)).issued 0 = 0 ∧ (spins 15 (paused.scan 0)).cursor = 0 ∧
    (spins 32 (paused.scan 0)).issued 0 = 4 := by decide +kernel

theorem lastGrant {x : World} (start : ReadyPass x) :
    ((walk a x (List.replicate 32 (.scan 0))).wire 0 0).grants = [4] := by
  let y := walk a x (List.replicate 31 (.scan 0))
  have hy : World.Reach a y := walk.reach start.reach _
  have prev : (y.scan 0).issued 0 = 0 := by
    unfold y
    rw [(inWorld _ start.live start.now _).1,start.saved]
    decide +kernel
  have history := ((World.valid hy).wire 0 0).grants
  rw [prev] at history
  have init := Nat.eq_zero_of_le_zero history.bound
  rw [init] at history
  let z := y.advance a (.scan 0) (current (y.cut a))
  have one : walk a x (List.replicate 32 (.scan 0)) = z := by
    rw [show List.replicate 32 (Site.scan 0) = List.replicate 31 (.scan 0) ++ [.scan 0] by decide]
    simp only [walk,List.foldl_append]; rfl
  have post : (z.scan 0).issued 0 = 4 := by
    rw [← one,(inWorld _ start.live start.now _).1,start.saved]
    exact delayed.2.2.2.2
  rw [one]
  change ((y.wire 0 0).credit ((y.scan 0).issued 0) ((z.scan 0).issued 0)).grants = [4]
  simp [Wire.credit,post,prev,history.drained]

/-- Finishing the old pass alone cannot issue. Seventeen more actual
attempts suffice for a fresh pass, triggering one full four-ticket delta.
The reverse credit remains pending until a different site applies it. -/
theorem oldAndNew :
    ∃ x, ReadyPass x ∧
      let y := walk a x (List.replicate 15 (.scan 0))
      let z := walk a x (List.replicate 32 (.scan 0))
      World.Reach a y ∧ World.Reach a z ∧
      (x.scan 0).sample (activeLane 0) = some 0 ∧ (x.scan 0).issued 0 = 0 ∧
      (y.scan 0).issued 0 = 0 ∧ (y.scan 0).cursor = 0 ∧
      (z.scan 0).issued 0 = 4 ∧ (z.wire 0 0).grants = [4] ∧ z.heads 0 0 = 0 ∧ z.waiting a (.apply 0 0) := by
  obtain ⟨i,start⟩ := oldMinimum
  let x := other.state i
  have first := inWorld x start.live start.now 15
  have both := inWorld x start.live start.now 32
  have scan : x.scan 0 = paused.scan 0 := start.saved
  have zero : (x.scan 0).issued 0 = 0 := by rw [scan]; rfl
  have pre : x.heads 0 0 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans ((other.sound i).wire 0 0).grants.bound (Nat.le_of_eq zero))
  refine ⟨x,start,walk.reach start.reach _,walk.reach start.reach _,?_,zero,?_,?_,?_,
    lastGrant start,both.2.trans pre,?_⟩
  · rw [scan]; exact delayed.2.1
  · rw [first.1,scan]; exact delayed.2.2.1
  · rw [first.1,scan]; exact delayed.2.2.2.1
  · rw [both.1,scan]; exact delayed.2.2.2.2
  · simp only [World.waiting,both.2,pre,both.1,scan,delayed.2.2.2.2]
    decide

#assert_proof_axioms oldMinimum
#assert_proof_axioms oldAndNew
end Q1.Progress.Cases.Pressure
