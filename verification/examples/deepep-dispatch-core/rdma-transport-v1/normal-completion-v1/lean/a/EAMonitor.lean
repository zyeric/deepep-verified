import EALocal
import VFeed

/-! One-step admission on the original Choice clock. A test of this step
uses the projected endpoint bits, never the earlier cumulative verdict.
The raw observer can therefore keep diagnosing even after a rejection. -/
namespace Q1.Progress.Evening.Monitor
open CreditBridge CreditBridge.Lift Viability

variable {a : Input} {d : D} {l : Launch} {v : Pair.Trace l}

/-- The cached flags may already commit the final visit. Check the
post-step board, including all 32 lanes, at that exact transition. -/
def LastSplit (d : D) (site : Site) (old new : Scanner) : Prop :=
  site = .scan d ∧ phase old = 14 ∧ phase new = 15 ∧ ¬ Aligned new

instance (d site old new) : Decidable (LastSplit d site old new) := by
  unfold LastSplit
  infer_instance

/-- Use the V letter for the actual effective read and close test. The
one-step view is only queried at 0 and 1. Its sample function is unchanged. -/
def trial (x : Screen.Machine a d) (o : Attempt) : Bool :=
  let view := driveRun x.reached (fun _ => o)
  decide (Screen.Legal (Screen.unpack x.monitor).seen (Screen.label view d 0) ∧
    ¬ LastSplit d o.site (x.state.scan d) ((view.state 1).scan d))

theorem trial_iff (u : Run a) (d i) :
    trial (Screen.bindAt u d i) (u.offer i) = true ↔ Allow u d i := by
  let view := driveRun (u.reached i) (fun _ => u.offer i)
  have eq : Screen.label view d 0 = Screen.label u d i := by
    unfold Screen.label
    rw [u.next i]
    rfl
  have state : board view d 1 = board u d (i+1) :=
    congrArg (fun z : World => z.scan d) (u.next i).symm
  unfold trial
  rw [decide_eq_true_eq]
  change Screen.Legal (Screen.unpack (Screen.pack (Screen.read u d i))).seen
      (Screen.label view d 0) ∧
      ¬ LastSplit d (u.site i) (board u d i) (board view d 1) ↔ Allow u d i
  rw [Screen.unpack_pack,eq,Screen.legal_iff,state,Allow]
  unfold LastSplit SplitAtLast
  rw [aligned_iff]

/-- Store the native state once per channel. Use materialized V.Packed
projections for the two domains. Proof fields have no runtime payload. -/
structure Side (a : Input) where
  state : World
  reached : World.Reach a state
  first : Screen.Packed a 0
  second : Screen.Packed a 1

def Side.domain (x : Side a) (d : D) : Screen.Machine a d :=
  ⟨x.state,x.reached,Fin.cases (motive := fun i => Screen.Packed a i) x.first
    (fun j => Fin.cases (motive := fun i => Screen.Packed a (Fin.succ i))
      x.second (fun i => Fin.elim0 i) j) d⟩

def Side.start (a : Input) : Side a :=
  ⟨World.initial a,.initial,Screen.pack (Screen.empty a 0),Screen.pack (Screen.empty a 1)⟩

def Side.bindAt (u : Run a) (i : Nat) : Side a :=
  ⟨u.state i,u.reached i,Screen.pack (Screen.read u 0 i),Screen.pack (Screen.read u 1 i)⟩

def Side.feed (x : Side a) (o : Attempt) : Side a :=
  let view := driveRun x.reached (fun _ => o)
  ⟨view.state 1,view.reached 1,Screen.step x.first (Screen.label view 0 0),
    Screen.step x.second (Screen.label view 1 0)⟩

theorem Side.same {x y : Side a} (h : ∀ d, x.domain d = y.domain d) : x = y := by
  have state : x.state = y.state := congrArg (fun z : Screen.Machine a 0 => z.state) (h 0)
  have first : x.first = y.first := congrArg (fun z : Screen.Machine a 0 => z.monitor) (h 0)
  have second : x.second = y.second := congrArg (fun z : Screen.Machine a 1 => z.monitor) (h 1)
  cases x
  cases y
  simp_all

structure Machine (l : Launch) where
  first : Side (l.slice 0)
  second : Side (l.slice 1)

def channel (x : Machine l) (c : D) : Side (l.slice c) :=
  Fin.cases (motive := fun i => Side (l.slice i)) x.first (fun j =>
    Fin.cases (motive := fun i => Side (l.slice (Fin.succ i))) x.second (fun i => Fin.elim0 i) j) c

def project (x : Machine l) (c d : D) := (channel x c).domain d

def start (l : Launch) : Machine l := ⟨Side.start _,Side.start _⟩

def bindAt (v : Pair.Trace l) (i : Nat) : Machine l :=
  ⟨Side.bindAt (v.channel 0) i,Side.bindAt (v.channel 1) i⟩

/-- Feed *both* projections, including the unselected native idle. -/
def feed (x : Machine l) (k : Choice) : Machine l :=
  ⟨x.first.feed (k.atChannel 0),x.second.feed (k.atChannel 1)⟩

def permit (x : Machine l) (k : Choice) : Bool :=
  decide (∀ c d, trial (project x c d) (k.atChannel c) = true)

def observe (l : Launch) (p : List Choice) : Machine l := p.foldl feed (start l)

theorem same {x y : Machine l} (h : ∀ c d, project x c d = project y c d) : x = y := by
  have first : x.first = y.first := Side.same (h 0)
  have second : x.second = y.second := Side.same (h 1)
  cases x
  cases y
  simp_all

theorem project_bind (v : Pair.Trace l) (i c d) :
    project (bindAt v i) c d = Screen.bindAt (v.channel c) d i := by
  rcases two c with rfl | rfl <;> rcases two d with rfl | rfl <;> rfl

theorem project_feed (x : Machine l) (k c d) :
    project (feed x k) c d = Screen.feed (project x c d) (k.atChannel c) := by
  rcases two c with rfl | rfl <;> rcases two d with rfl | rfl <;> rfl

theorem initial (init : v.state 0 = Pair.initial l) : start l = bindAt v 0 := by
  apply same
  intro c d
  rw [project_bind]
  apply Screen.sameMachine
  · have cold : (v.channel c).state 0 = World.initial (l.slice c) := congrFun init c
    rcases two c with rfl | rfl <;> exact cold.symm
  · rcases two c with rfl | rfl <;> rcases two d with rfl | rfl <;> rfl

theorem next (v : Pair.Trace l) (i : Nat) :
    feed (bindAt v i) (v.offer i) = bindAt v (i+1) := by
  apply same
  intro c d
  rw [project_feed,project_bind,project_bind]
  exact Screen.next (v.channel c) d i

theorem replay (init : v.state 0 = Pair.initial l) (i : Nat) :
    observe l (Native.tape v.offer i) = bindAt v i := by
  induction i with
  | zero => exact initial init
  | succ i ih =>
    unfold observe at *
    rw [Native.tape_succ,List.foldl_append,ih]
    exact next v i

/-- No condition on prefix acceptance or future service. -/
theorem permit_iff (v : Pair.Trace l) (i : Nat) :
    permit (bindAt v i) (v.offer i) = true ↔ Guard v i := by
  rw [permit,decide_eq_true_eq,Guard]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro d
  rw [project_bind]
  exact trial_iff (v.channel c) d i

theorem online_iff (init : v.state 0 = Pair.initial l) (i : Nat) :
    permit (observe l (Native.tape v.offer i)) (v.offer i) = true ↔ Guard v i := by
  rw [replay init,permit_iff]

#assert_proof_axioms trial_iff
#assert_proof_axioms Side.same
#assert_proof_axioms same
#assert_proof_axioms project_bind
#assert_proof_axioms project_feed
#assert_proof_axioms initial
#assert_proof_axioms next
#assert_proof_axioms replay
#assert_proof_axioms permit_iff
#assert_proof_axioms online_iff
end Q1.Progress.Evening.Monitor
