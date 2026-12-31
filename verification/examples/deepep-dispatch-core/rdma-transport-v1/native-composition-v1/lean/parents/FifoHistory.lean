import ProgressRouted

/-! Exact lists of cumulative control endpoints at arbitrary prefixes.
No fairness, completed execution or acquired payload is required. -/
namespace Q1.Progress.Extra.Fifo

def inc (i j : Nat) := if i < j then [j] else []

def history (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => history f n ++ inc (f n) (f (n+1))

def At (f : Nat → Nat) (i value : Nat) := f i < f (i+1) ∧ f (i+1) = value

theorem occurrence (f : Nat → Nat) (n m : Nat) :
    m ∈ history f n ↔ ∃ i, i < n ∧ At f i m := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history,List.mem_append,ih]
    have here : m ∈ inc (f n) (f (n+1)) ↔ At f n m := by
      unfold inc At
      split <;> simp_all [eq_comm] <;> omega
    rw [here]
    constructor
    · rintro (⟨i,lt,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,Nat.lt_succ_self n,h⟩
    · rintro ⟨i,lt,h⟩
      by_cases same : i = n
      · exact .inr (same ▸ h)
      · exact .inl ⟨i,by omega,h⟩

theorem unique {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j) {i j m : Nat}
    (hi : At f i m) (hj : At f j m) : i = j := by
  unfold At at *
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := mono (i+1) j h; omega
  · exact h
  · have := mono (j+1) i h; omega

theorem localData {x : Wire} {n ready old : Nat} (ok : x.Sound n ready old) (op : WireOp) :
    let y := x.attempt n ready op
    x.data ++ inc x.sent y.sent = inc x.published y.published ++ y.data ∧
    x.grants = inc x.applied y.applied ++ y.grants := by
  cases op with
  | rest => simp [Wire.attempt,inc]
  | submit obs =>
    simp only [Wire.attempt]
    split
    · rename_i guard
      have up : x.sent < min (x.sent+2) (min obs ready) := by omega
      simp [inc,up]
    · simp [inc]
  | deliver =>
    cases eq : x.data with
    | nil => simp [Wire.attempt,eq,inc]
    | cons hd tail =>
      have queue := ok.data
      rw [eq] at queue
      cases queue with
      | cons lt _ => simp [Wire.attempt,eq,inc,lt]
  | apply =>
    cases eq : x.grants with
    | nil => simp [Wire.attempt,eq,inc]
    | cons hd tail =>
      have queue := ok.grants
      rw [eq] at queue
      cases queue with
      | cons lt _ => simp [Wire.attempt,eq,inc,lt]

theorem balance {x : Wire} {n ready old : Nat} (ok : x.Sound n ready old)
    (op : WireOp) (new : Nat) :
    let y := (x.attempt n ready op).credit old new
    x.data ++ inc x.sent y.sent = inc x.published y.published ++ y.data ∧
    x.grants ++ inc old new = inc x.applied y.applied ++ y.grants := by
  have h := localData ok op
  dsimp only at h
  simp only [Wire.credit]
  split
  · rename_i lt
    simp only [inc,lt,ite_true] at h ⊢
    rw [h.2,List.append_assoc]
    exact ⟨h.1,rfl⟩
  · rename_i notLess
    simp only [inc,ite_eq_right notLess,List.append_nil] at h ⊢
    exact h

variable {a : Input} (u : Run a) (d : D) (s : S)

def submitted (i) := ((u.state i).wire d s).sent
def landed (i) := (u.state i).tails d s
def issued (i) := ((u.state i).scan d).issued s
def applied (i) := (u.state i).heads s d

theorem one (i) :
    let x := (u.state i).wire d s
    let y := (u.state (i+1)).wire d s
    x.data ++ inc (submitted u d s i) (submitted u d s (i+1)) =
      inc (landed u d s i) (landed u d s (i+1)) ++ y.data ∧
    x.grants ++ inc (issued u d s i) (issued u d s (i+1)) =
      inc (applied u d s i) (applied u d s (i+1)) ++ y.grants := by
  simp only [submitted,landed,issued,applied]
  rw [u.next]
  exact balance ((u.sound i).wire d s) ((u.site i).wire (u.values i) d s)
    (((u.state i).advance a (u.site i) (u.values i)).scan d |>.issued s)

theorem all (i : Nat) :
    ((u.state 0).wire d s).data ++ history (submitted u d s) i =
      history (landed u d s) i ++ ((u.state i).wire d s).data ∧
    ((u.state 0).wire d s).grants ++ history (issued u d s) i =
      history (applied u d s) i ++ ((u.state i).wire d s).grants := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    constructor
    · rw [history,history,← List.append_assoc,ih.1,List.append_assoc,
        (one u d s i).1,← List.append_assoc]
    · rw [history,history,← List.append_assoc,ih.2,List.append_assoc,
        (one u d s i).2,← List.append_assoc]

#assert_proof_axioms occurrence
#assert_proof_axioms unique
#assert_proof_axioms all
end Q1.Progress.Extra.Fifo
