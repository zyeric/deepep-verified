import ScalarPoll

/-! On an unchanged cut the forwarder cannot cross a publication
boundary. Within one polling stage only one register can vary. -/
namespace Q1.Progress.Extra.Poll
open N9.ForwarderBatch (State Phase Step Event Inputs setSource)

def stage : Phase → Nat
  | .outer => 0 | .nvlRoom => 1 | .poll => 2 | _ => 3

def baseRoom (x : State) := {x with nvlHead := 0}
def basePoll (x : State) := {x with lastPoll := 0}

variable {cfg : Inputs} {x y : State} {e : Event}

theorem up (edge : Step cfg x e y)
    (no : x.phase = .publish → y.phase = .publish) : stage x.phase ≤ stage y.phase := by
  cases edge with
  | outer h | room h | readNvlHead h | retire h | inspect h | copy h | skip h | waited h
  | report h => simp [h,stage,State.inspected,State.selected,State.reported]
  | poll h =>
    simp only [h,State.polled]
    split <;> simp [stage]
  | publish h => exact (by have bad := no h; contradiction)

theorem roomStep (edge : Step cfg x e y)
    (pre : x.phase = .nvlRoom) (post : y.phase = .nvlRoom) :
    baseRoom y = baseRoom x := by
  cases edge <;> simp_all [baseRoom]

theorem failed {sample : Option Nat} (legit : x.admitsPoll cfg sample)
    (healthy : (Event.pollSource x.candidate sample).nonRegressive x)
    (miss : ¬ x.pollReady sample) : x.polledTail sample = x.rdmaTail x.candidate := by
  cases sample with
  | none => rfl
  | some t =>
    have reads := legit.1
    have lo : x.rdmaTail x.candidate ≤ t := healthy
    have hi : t ≤ x.rdmaHead x.candidate :=
      Nat.le_of_not_gt fun lt => miss ⟨reads.1,lt⟩
    exact Nat.le_antisymm (Nat.le_trans hi (Nat.le_of_eq reads.2)) lo

theorem pollStep (edge : Step cfg x e y) (good : e.nonRegressive x)
    (pre : x.phase = .poll) (post : y.phase = .poll) : basePoll y = basePoll x := by
  cases edge with
  | @poll sample phase legal =>
    have miss : ¬ x.pollReady sample := by
      intro yes; simp [State.polled,yes] at post
    have tail := failed legal good miss
    have frame : setSource x.rdmaTail x.candidate (x.rdmaTail x.candidate) = x.rdmaTail := by
      funext s; by_cases same : s = x.candidate <;> simp [same]
    simp only [basePoll,State.polled,tail,frame,ite_eq_right miss]
    cases x
    simp_all
  | _ => simp_all

theorem room_iff (p : Phase) : stage p = 1 ↔ p = .nvlRoom := by
  cases p <;> simp [stage]

theorem poll_iff (p : Phase) : stage p = 2 ↔ p = .poll := by
  cases p <;> simp [stage]

variable {a : Input} {u : Run a} {n : Nat} (flat : Plateau u n) (d : D) (r : R)
include flat

theorem monotone (i) (late : n ≤ i) :
    stage (u.owner d r i).phase ≤ stage (u.owner d r (i+1)).phase := by
  cases ev : u.event d r i with
  | none => rw [u.ignored ev]; exact Nat.le_refl _
  | some e =>
    apply up (u.emitted ev)
    intro pre
    have old := (((u.sound i).endp d r).pending).mp pre
    apply (((u.sound (i+1)).endp d r).pending).mpr
    change ((u.cut (i+1)).port d r).postedInputs < ((u.cut (i+1)).port d r).seen
    rw [flat.same (i+1) (by omega),← flat.same i late]
    exact old

theorem along {i j} (late : n ≤ i) (le : i ≤ j) :
    stage (u.owner d r i).phase ≤ stage (u.owner d r j).phase := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k hk ih => exact Nat.le_trans ih (monotone flat d r k (Nat.le_trans late hk))

theorem unchanged {i j} (late : n ≤ i) (le : i ≤ j)
    (same : stage (u.owner d r i).phase = stage (u.owner d r j).phase) :
    ((u.owner d r i).phase = .nvlRoom → baseRoom (u.owner d r i) = baseRoom (u.owner d r j)) ∧
    ((u.owner d r i).phase = .poll → basePoll (u.owner d r i) = basePoll (u.owner d r j)) := by
  induction le with
  | refl => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | @step k hk ih =>
    have lo := along flat d r late hk
    have hi := monotone flat d r k (Nat.le_trans late hk)
    have mid := Nat.le_antisymm lo (Nat.le_trans hi (Nat.le_of_eq same.symm))
    cases ev : u.event d r k with
    | none =>
      rw [u.ignored ev]
      exact ih mid
    | some e =>
      have data := u.records d r k
      rw [ev] at data
      constructor
      · intro room
        have val := (room_iff _).mpr room
        exact ((ih mid).1 room).trans (roomStep data.1 ((room_iff _).mp (mid.symm.trans val))
          ((room_iff _).mp (same.symm.trans val))).symm
      · intro poll
        have val := (poll_iff _).mpr poll
        exact ((ih mid).2 poll).trans (pollStep data.1 data.2 ((poll_iff _).mp (mid.symm.trans val))
          ((poll_iff _).mp (same.symm.trans val))).symm

#assert_proof_axioms up
#assert_proof_axioms failed
#assert_proof_axioms unchanged
end Q1.Progress.Extra.Poll
