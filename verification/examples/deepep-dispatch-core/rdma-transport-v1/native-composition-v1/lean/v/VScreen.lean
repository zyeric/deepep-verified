import VBoundary

/-! A streaming finite monitor for projected native observations. The
native machine supplies this step's values and request bits. The monitor
retains only endpoint membership and a replay bit, plus two current guards.
It is not a finite encoding of the underlying native World. -/
namespace Q1.Progress.Viability.Screen
open CreditBridge CreditBridge.Lift
open Extra.Fifo (applied report)
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {d : D} {u : Run a} {i n : Nat}

abbrev Level (a : Input) (d : D) (s : S) := Fin (a.total d s + 1)
abbrev Key := Option R
abbrev Bits (a : Input) (d : D) := (s : S) → Key → Level a d s → Bool

structure Letter (a : Input) (d : D) where
  atWord : (s : S) → Key → Level a d s
  needs : S → Key → Bool
  observedValue : (s : S) → Key → Level a d s
  closeOk : Bool
  later : Mode → Bool

structure Memory (a : Input) (d : D) where
  seen : Bits a d
  replay : Bool
  ready : Mode → Bool

def empty (a : Input) (d : D) : Memory a d :=
  ⟨fun _ _ _ => false,true,fun _ => true⟩

def insert (h : Bits a d) (x : Letter a d) : Bits a d :=
  fun s k y => h s k y || decide (x.atWord s k = y)

def allowed (h : Bits a d) (x : Letter a d) (s : S) (k : Key) : Bool :=
  !x.needs s k || insert h x s k (x.observedValue s k)

def Legal (h : Bits a d) (x : Letter a d) : Prop :=
  (∀ s, allowed h x s none = true) ∧
  (∀ s r, allowed h x s (some r) = true) ∧ x.closeOk = true

instance (h : Bits a d) (x) : Decidable (Legal h x) := by unfold Legal; infer_instance

def advance (h : Memory a d) (x : Letter a d) : Memory a d :=
  ⟨insert h.seen x,h.replay && decide (Legal h.seen x),x.later⟩

def accept (h : Memory a d) (m : Mode) := h.replay && h.ready m

/-- The level types have room for every endpoint, including the current one. -/
theorem bounds (u : Run a) (d : D) (s : S) (i : Nat) :
    applied u d s i ≤ a.total d s ∧ ∀ r, report u d s r i ≤ a.total d s := by
  have val := u.valid i
  have b := val.links d s
  have bound r : ((u.cut i).port d r).report s ≤ a.total d s :=
    Nat.le_trans (val.inspected d r s) (Nat.le_trans b.visible (Nat.le_trans b.submitted b.readyBound))
  exact ⟨Nat.le_trans b.landed (Nat.le_trans (val.issued d 0 s) (bound 0)),bound⟩

def words (u : Run a) (d : D) (i : Nat) (s : S) : Key → Level a d s
  | none => ⟨applied u d s i,Nat.lt_succ_of_le (bounds u d s i).1⟩
  | some r => ⟨report u d s r i,Nat.lt_succ_of_le ((bounds u d s i).2 r)⟩

def want (u : Run a) (d : D) (i : Nat) (s : S) : Key → Bool
  | none => decide (∃ w : W, requestAt u d s w i)
  | some r => decide ((u.state i).asks a (activeLane s) (u.site i) = some (.report d r s))

def sample (u : Run a) (d : D) (i : Nat) (s : S) : Key → Level a d s
  | none => ⟨u.values i (.credit d s) (activeLane d),Nat.lt_succ_of_le
      (Nat.le_trans (valueBound u i (.credit d s) (activeLane d)) (bounds u d s i).1)⟩
  | some r => ⟨raw u d s r i,Nat.lt_succ_of_le
      (Nat.le_trans (Nat.min_le_right _ _) ((bounds u d s i).2 r))⟩

def closing (u : Run a) (d : D) (i : Nat) : Prop :=
  u.site i = .scan d → (board u d i).exited = false → (board u d i).cursor = 8 →
    Votes (board u d i)

instance (u : Run a) (d i) : Decidable (closing u d i) := by
  unfold closing Votes
  infer_instance

def label (u : Run a) (d : D) (i : Nat) : Letter a d :=
  ⟨words u d i,want u d i,sample u d i,decide (closing u d i),
    fun m => decide (Prepared m (u.state (i+1)) d)⟩

def read (u : Run a) (d : D) : Nat → Memory a d
  | 0 => empty a d
  | n+1 => advance (read u d n) (label u d n)

theorem member (u : Run a) (d n s k y) :
    (read u d n).seen s k y = true ↔ ∃ j, j < n ∧ words u d j s k = y := by
  induction n with
  | zero => simp [read,empty]
  | succ n ih =>
    change (insert (read u d n).seen (label u d n)) s k y = true ↔ _
    rw [insert,Bool.or_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro (⟨j,lt,eq⟩ | eq)
      · exact ⟨j,by omega,eq⟩
      exact ⟨n,Nat.lt_succ_self n,eq⟩
    rintro ⟨j,lt,eq⟩
    by_cases last : j = n
    · subst j; exact .inr eq
    exact .inl ⟨j,by omega,eq⟩

theorem ask_iff (u : Run a) (d i s k) :
    allowed (read u d i).seen (label u d i) s k = true ↔
      want u d i s k = true → ∃ j, j ≤ i ∧
        (words u d j s k).val = (sample u d i s k).val := by
  change (!want u d i s k || (read u d (i+1)).seen s k (sample u d i s k)) = true ↔ _
  rw [Bool.or_eq_true,member]
  cases e : want u d i s k <;> simp [Nat.lt_succ_iff,Fin.ext_iff]

theorem legal_iff (u : Run a) (d i) :
    Legal (read u d i).seen (label u d i) ↔ ReadAt u d i := by
  constructor
  · rintro ⟨cr,sr,cl⟩
    refine ⟨?_,?_,of_decide_eq_true cl⟩
    · intro s w req
      have eq := (ask_iff _ _ _ _ _).mp (cr s)
        (decide_eq_true (Exists.intro w ((request_iff _ _ _ _ _).mpr req)))
      exact eq
    · intro s r ask
      exact (ask_iff _ _ _ _ _).mp (sr s r) (decide_eq_true ask)
  intro ok
  refine ⟨?_,?_,decide_eq_true (show closing u d i from ok.exit)⟩
  · intro s
    apply (ask_iff _ _ _ _ _).mpr
    intro yes
    have ask : ∃ w, requestAt u d s w i := of_decide_eq_true yes
    obtain ⟨w,req⟩ := ask
    have needed := (request_iff _ _ _ _ _).mp req
    exact ok.credit s w needed
  · intro s r
    apply (ask_iff _ _ _ _ _).mpr
    exact fun yes => ok.scan s r (of_decide_eq_true yes)

theorem exactBit (u : Run a) (d n) :
    (read u d n).replay = true ↔ Reads u d n := by
  induction n with
  | zero => simp [read,empty,Reads]
  | succ i ih =>
    change ((read u d i).replay && decide (Legal (read u d i).seen (label u d i))) = true ↔ _
    rw [Bool.and_eq_true,ih,decide_eq_true_eq,legal_iff]
    constructor
    · rintro ⟨prev,last⟩ j lt
      by_cases eq : j = i
      · subst j; exact last
      exact prev j (by omega)
    exact fun h => ⟨fun j lt => h j (by omega),h i (Nat.lt_succ_self i)⟩

theorem test (init : u.state 0 = World.initial a) (d n m) :
    accept (read u d n) m = true ↔ Viable m u d n := by
  rw [accept,Bool.and_eq_true,exactBit,Viable]
  apply and_congr_right
  intro _
  cases n with
  | zero =>
    simp only [read,empty,init,true_iff]
    exact Or.inl (whenEmpty rfl rfl)
  | succ n =>
    change decide (Prepared m (u.state (n+1)) d) = true ↔ _
    rw [decide_eq_true_eq]

#assert_proof_axioms member
#assert_proof_axioms legal_iff
#assert_proof_axioms exactBit
#assert_proof_axioms test
end Q1.Progress.Viability.Screen
