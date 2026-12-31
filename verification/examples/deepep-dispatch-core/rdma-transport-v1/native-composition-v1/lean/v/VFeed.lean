import VPacked

/-! One native World and one fixed-size projected monitor suffice to
process the raw tape left to right. The run used at a step is evaluated
only at indices 0 and 1. The monitor itself never keeps the tape. -/
namespace Q1.Progress.Viability.Screen
open CreditBridge CreditBridge.Lift
variable {a : Input} {d : D} {u : Run a}

structure Machine (a : Input) (d : D) where
  state : World
  reached : World.Reach a state
  monitor : Packed a d

def start (a : Input) (d : D) : Machine a d :=
  ⟨World.initial a,.initial,pack (empty a d)⟩

def feed (x : Machine a d) (o : Attempt) : Machine a d :=
  let view := driveRun x.reached (fun _ => o)
  ⟨view.state 1,view.reached 1,step x.monitor (label view d 0)⟩

def bindAt (u : Run a) (d : D) (n : Nat) : Machine a d :=
  ⟨u.state n,u.reached n,pack (read u d n)⟩

theorem sameMachine {x y : Machine a d} (state : x.state = y.state)
    (monitor : x.monitor = y.monitor) : x = y := by
  cases x
  cases y
  simp_all

theorem next (u : Run a) (d n) : feed (bindAt u d n) (u.offer n) = bindAt u d (n+1) := by
  let view := driveRun (u.reached n) (fun _ => u.offer n)
  have eq : label view d 0 = label u d n := by
    unfold label
    rw [u.next n]
    rfl
  apply sameMachine
  · exact (u.next n).symm
  · change step (pack (read u d n)) (label view d 0) = pack (read u d (n+1))
    rw [eq,step,unpack_pack]
    rfl

theorem replay (init : u.state 0 = World.initial a) (d n) :
    (Tape u n).foldl feed (start a d) = bindAt u d n := by
  induction n with
  | zero => exact sameMachine init.symm rfl
  | succ n ih =>
    have eq : Tape u (n+1) = Tape u n ++ [u.offer n] := by
      simp [Tape,List.range_succ]
    rw [eq,List.foldl_append,ih]
    exact next u d n

def runTest (m : Mode) (a : Input) (d : D) (xs : List Attempt) :=
  accept (unpack (xs.foldl feed (start a d)).monitor) m

theorem online_iff (init : u.state 0 = World.initial a) (m c d n) :
    runTest m a d (Tape u n) = true ↔ CanFinish m u c d n := by
  rw [runTest,replay init]
  change accept (unpack (pack (read u d n))) m = true ↔ _
  rw [unpack_pack,test init,viable_iff init]

theorem list_iff (xs : List Attempt) (m a d) : runTest m a d xs = check m a d xs := by
  let u := follow a xs
  have cold : u.state 0 = World.initial a := rfl
  have eq : Tape u xs.length = xs := preserved a xs
  have both := (online_iff cold m 0 d xs.length).trans
    ((viable_iff cold m 0 d xs.length).symm.trans (check_iff cold m d xs.length).symm)
  rw [eq] at both
  exact Bool.eq_iff_iff.mpr both

theorem sameFuture {v : Run a} {n j : Nat}
    (left : u.state 0 = World.initial a) (right : v.state 0 = World.initial a)
    (state : u.state n = v.state j) (code : SameCode u v d n j) (xs : List Attempt) (m) :
    check m a d (Tape u n ++ xs) = check m a d (Tape v j ++ xs) := by
  unfold SameCode at code
  rw [record,record] at code
  have same : bindAt u d n = bindAt v d j := sameMachine state code
  rw [← list_iff,← list_iff,runTest,runTest,List.foldl_append,List.foldl_append,
    replay left,replay right,same]

#assert_proof_axioms next
#assert_proof_axioms replay
#assert_proof_axioms online_iff
#assert_proof_axioms list_iff
#assert_proof_axioms sameFuture
end Q1.Progress.Viability.Screen
