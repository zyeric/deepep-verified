import ODWorkerLoop

/-! Generate the actual Q1 Pair.tick sequence from grants and raw
sample functions. No token index, current site or completion is supplied. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def roles : List Role :=
  ((List.finRange 2).flatMap fun s =>
    ((List.finRange 7).map fun w => Role.sender s w) ++ [.senderCoord s]) ++
  ((List.finRange 2).flatMap fun d =>
    ((List.finRange 2).map fun s => Role.link d s) ++ [.forwardCoord d] ++
    ((List.finRange 8).flatMap fun r => [Role.forward d r,Role.reader d r]))

def actors : List Actor :=
  (List.finRange 2).flatMap fun c => roles.map (fun r => (c,r))

theorem member (a : Actor) : a ∈ actors := by
  obtain ⟨c,r⟩ := a
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_finRange _,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
  cases r <;> simp [roles]

theorem layout : roles.length = 54 ∧ actors.length = 108 := by decide

def rotate (i : Nat) : Option Actor := some (cycle actors (0,.forwardCoord 0) i)

def resume (before : Dispatch) (n : Nat) : Dispatch :=
  fun i => if i < n then before i else rotate i

theorem regular : Recurs rotate := by
  intro a n
  obtain ⟨i,le,h⟩ := repeats (0,.forwardCoord 0) (member a) n
  exact ⟨i,le,congrArg some h⟩

theorem resumed (before : Dispatch) (n : Nat) : Recurs (resume before n) := by
  intro a t
  obtain ⟨i,le,h⟩ := regular a (max n t)
  exact ⟨i,by omega,by rw [resume,ite_eq_right (by omega),h]⟩

abbrev Samples := Nat → L → Option Nat

def command (B : Launch) (d : Dispatch) (s : Samples) (i : Nat) (x : Pair.State) : Choice :=
  let ck := select B x d i
  ⟨ck.1,⟨ck.2,s i⟩⟩

def execute (B : Launch) (x : Pair.State) (d : Dispatch) (s : Samples) : Nat → Pair.State
  | 0 => x
  | i+1 =>
    let y := execute B x d s i
    (Pair.tick B (command B d s i y) y).getD y

variable {B : Launch} {x : Pair.State} {v : Pair.Trace B} {d : Dispatch}

def driveFrom (hx : Pair.Reach B x) (d : Dispatch) (s : Samples) : Pair.Trace B where
  state := execute B x d s
  offer i := command B d s i (execute B x d s i)
  origin := hx
  step _ := rfl

theorem generated (hx : Pair.Reach B x) (d : Dispatch) (s : Samples) :
    Follows (driveFrom hx d s) d := fun _ => rfl

def recorded (v : Pair.Trace B) : Samples := fun i => (v.offer i).offer.sample

theorem decoded (h : Follows v d) (i : Nat) :
    command B d (recorded v) i (v.state i) = v.offer i := by
  unfold command
  rw [← h i]
  rfl

/-- Reconstruct the whole offer, even when the transition was a stutter.
The supplied schedule and the recorded sample functions are kept fixed. -/
theorem reconstruct (h : Follows v d) :
    (driveFrom v.origin d (recorded v)).state = v.state ∧
    (driveFrom v.origin d (recorded v)).offer = v.offer := by
  have same (i : Nat) : execute B (v.state 0) d (recorded v) i = v.state i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [execute,ih]
      change (Pair.tick B (command B d (recorded v) i (v.state i)) (v.state i)).getD _ = _
      rw [decoded h i,v.step]
      rfl
  refine ⟨funext same,funext fun i => ?_⟩
  change command B d (recorded v) i (execute B (v.state 0) d (recorded v) i) = _
  rw [same,decoded h]

theorem exactDrive :
    Follows v d ↔
      (driveFrom v.origin d (recorded v)).state = v.state ∧
      (driveFrom v.origin d (recorded v)).offer = v.offer := by
  refine ⟨reconstruct,?_⟩
  rintro ⟨state,offer⟩ i
  have record := generated v.origin d (recorded v) i
  rw [state,offer] at record
  exact record

theorem schedulable (hx : Pair.Reach B x) (s : Samples) (before : Dispatch) (n : Nat) :
    let u := driveFrom hx (resume before n) s
    u.state 0 = x ∧ (∀ i, (u.offer i).offer.sample = s i) ∧
      (∀ i, i < n → resume before n i = before i) ∧ Turns u (Watch.counter u) := by
  exact ⟨rfl,fun _ => rfl,fun i lt => by rw [resume,ite_eq_left lt],
    turns (generated _ _ _) (resumed before n)⟩

#assert_proof_axioms member
#assert_proof_axioms layout
#assert_proof_axioms regular
#assert_proof_axioms resumed
#assert_proof_axioms generated
#assert_proof_axioms decoded
#assert_proof_axioms reconstruct
#assert_proof_axioms exactDrive
#assert_proof_axioms schedulable
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew
