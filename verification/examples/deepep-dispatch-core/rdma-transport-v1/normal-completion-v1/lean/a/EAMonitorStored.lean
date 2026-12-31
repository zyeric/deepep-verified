import EAMonitorReplay

/-! Executable storage boundary. The gate may check just the selected
channel. Updating endpoint history still uses both channels at every tick.
This uses the native Evaluate interface already in the primary closure. -/
namespace Q1.Progress.Evening.Monitor
open CreditBridge CreditBridge.Lift Viability
variable {a : Input} {d : D} {l : Launch} {v : Pair.Trace l}

/-- No condition on prior acceptance or the contents of the bitmaps. -/
theorem trial_idle (x : Screen.Machine a d) : trial x (fresh .idle) = true := by
  let u := driveRun x.reached (fun _ => fresh .idle)
  have quiet : u.site 0 = .idle := rfl
  have need (s : S) (k : Screen.Key) : Screen.want u d 0 s k = false := by
    cases k with
    | none =>
      rw [Screen.want]
      apply decide_eq_false
      rintro ⟨_,_,hit,_⟩
      rw [quiet] at hit
      contradiction
    | some r =>
      rw [Screen.want]
      apply decide_eq_false
      rw [quiet]
      simp [World.asks]
  have allow (s k) :
      Screen.allowed (Screen.unpack x.monitor).seen (Screen.label u d 0) s k = true := by
    unfold Screen.allowed
    have no : (Screen.label u d 0).needs s k = false := need s k
    simp only [no,Bool.not_false,Bool.true_or]
  have endOk : Screen.closing u d 0 := by
    intro hit
    rw [quiet] at hit
    contradiction
  have legal : Screen.Legal (Screen.unpack x.monitor).seen (Screen.label u d 0) :=
    ⟨fun s => allow s none,fun s r => allow s (some r),decide_eq_true endOk⟩
  have noSplit : ¬ LastSplit d .idle (x.state.scan d) ((u.state 1).scan d) := by
    rintro ⟨hit,_⟩
    contradiction
  exact decide_eq_true (And.intro legal noSplit)

def selected (x : Machine l) (k : Choice) : Bool :=
  decide (∀ d, trial (project x k.channel d) k.offer = true)

theorem selected_eq (x : Machine l) (k : Choice) : selected x k = permit x k := by
  apply Bool.eq_iff_iff.mpr
  rw [selected,permit,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro h c d
    by_cases e : k.channel = c
    · subst c
      rw [Choice.atChannel,ite_eq_left rfl]
      exact h d
    rw [Choice.atChannel,ite_eq_right e]
    exact trial_idle _
  · intro h d
    have ok := h k.channel d
    rw [Choice.atChannel,ite_eq_left rfl] at ok
    exact ok

def Side.stored (x : Side a) (o : Attempt) :=
  Evaluate.advance a x.state o.site (x.state.values a o)

theorem Side.stored_eq (x : Side a) (o : Attempt) : x.stored o = (x.feed o).state := by
  have ok : (x.state.advance a o.site (x.state.values a o)).Sound a :=
    World.valid (x.feed o).reached
  exact Evaluate.advance_eq ok

def Side.consume (x : Side a) (o : Attempt) : Side a :=
  let y := x.feed o
  ⟨x.stored o,(x.stored_eq o).symm ▸ y.reached,y.first,y.second⟩

theorem Side.consume_eq (x : Side a) (o : Attempt) : x.consume o = x.feed o := by
  apply Side.same
  intro d
  apply Screen.sameMachine
  · exact x.stored_eq o
  · rcases two d with rfl | rfl <;> rfl

def consume (x : Machine l) (k : Choice) : Machine l :=
  ⟨x.first.consume (k.atChannel 0),x.second.consume (k.atChannel 1)⟩

theorem consume_eq : @consume l = @feed l := by
  funext x k
  rw [consume,feed,Side.consume_eq,Side.consume_eq]

def admit (x : Option (Machine l)) (k : Choice) : Option (Machine l) :=
  match x with
  | none => none
  | some pre => if selected pre k then some (consume pre k) else none

theorem admit_eq : @admit l = @push l := by
  funext x k
  cases x with
  | none => rfl
  | some x => simp only [admit,push,selected_eq,consume_eq]

def collect (l : Launch) (p : List Choice) := p.foldl consume (start l)
def accept (l : Launch) (p : List Choice) := p.foldl admit (some (start l))

theorem collect_eq (l : Launch) (p : List Choice) : collect l p = observe l p := by
  rw [collect,consume_eq,observe]

theorem accept_eq (l : Launch) (p : List Choice) : accept l p = enforce l p := by
  rw [accept,admit_eq,enforce]

theorem candidate_iff (init : v.state 0 = Pair.initial l) (n : Nat) :
    selected (collect l (Native.tape v.offer n)) (v.offer n) = true ↔ Guard v n := by
  rw [selected_eq,collect_eq,online_iff init]

theorem accepted_state (init : v.state 0 = Pair.initial l) (n : Nat) (x : Machine l) :
    accept l (Native.tape v.offer n) = some x ↔ Reach v n ∧ x = bindAt v n := by
  rw [accept_eq,enforce_iff init]

#assert_proof_axioms trial_idle
#assert_proof_axioms selected_eq
#assert_proof_axioms Side.stored_eq
#assert_proof_axioms Side.consume_eq
#assert_proof_axioms consume_eq
#assert_proof_axioms admit_eq
#assert_proof_axioms collect_eq
#assert_proof_axioms accept_eq
#assert_proof_axioms candidate_iff
#assert_proof_axioms accepted_state
end Q1.Progress.Evening.Monitor
