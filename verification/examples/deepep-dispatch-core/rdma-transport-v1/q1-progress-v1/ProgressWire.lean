import ProgressStable

namespace Q1.Progress

/-- Entries are absolute post-add prefixes, in issue order. One delivery
takes exactly one submitted endpoint. It cannot manufacture an intermediate
tail or split a reverse add into threshold-sized units. -/
inductive Inbox : Nat → List Nat → Nat → Prop
  | nil (i) : Inbox i [] i
  | cons {i j xs k} (lt : i < j) (rest : Inbox j xs k) : Inbox i (j :: xs) k

theorem Inbox.bound {i xs j} (h : Inbox i xs j) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons lt _ ih => omega

theorem Inbox.append {i xs j k} (h : Inbox i xs j) (lt : j < k) :
    Inbox i (xs ++ [k]) k := by
  induction h with
  | nil => exact .cons lt (.nil _)
  | cons le _ ih => exact .cons le (ih lt)

theorem Inbox.drained {i xs} (h : Inbox i xs i) : xs = [] := by
  cases h with
  | nil => rfl
  | cons lt rest => have := rest.bound; omega

theorem Inbox.available {i xs j} (h : Inbox i xs j) (behind : i < j) :
    ∃ a tail, xs = a :: tail ∧ i < a := by
  cases h with
  | nil => omega
  | cons lt _ => exact ⟨_,_,rfl,lt⟩

structure Wire where
  sent : Nat := 0
  published : Nat := 0
  applied : Nat := 0
  data : List Nat := []
  grants : List Nat := []
  deriving DecidableEq, Repr

inductive WireOp
  | rest
  | submit (observed : Nat)
  | deliver
  | apply
  deriving DecidableEq, Repr

namespace Wire

structure Sound (x : Wire) (n ready issued : Nat) : Prop where
  bound : x.sent ≤ ready
  data : Inbox x.published x.data x.sent
  grants : Inbox x.applied x.grants issued
  aligned : x.sent < n → x.sent % 2 = 0

structure Grows (x y : Wire) : Prop where
  sent : x.sent ≤ y.sent
  published : x.published ≤ y.published
  applied : x.applied ≤ y.applied

def attempt (x : Wire) (n ready : Nat) : WireOp → Wire
  | .rest => x
  | .submit observed =>
    let v := min observed ready
    if x.sent < v ∧ (x.sent + 2 ≤ v ∨ v = n) then
      let endPos := min (x.sent + 2) v
      {x with sent := endPos, data := x.data ++ [endPos]}
    else x
  | .deliver =>
    match x.data with
    | [] => x
    | endPos :: rest => {x with published := endPos, data := rest}
  | .apply =>
    match x.grants with
    | [] => x
    | endPos :: rest => {x with applied := endPos, grants := rest}

def credit (x : Wire) (old new : Nat) : Wire :=
  if old < new then {x with grants := x.grants ++ [new]} else x

@[simp] theorem sent_credit (x : Wire) (old new : Nat) :
    (x.credit old new).sent = x.sent := by unfold credit; split <;> rfl

@[simp] theorem pub_credit (x : Wire) (old new : Nat) :
    (x.credit old new).published = x.published := by unfold credit; split <;> rfl

@[simp] theorem applied_credit (x : Wire) (old new : Nat) :
    (x.credit old new).applied = x.applied := by unfold credit; split <;> rfl

variable {x y : Wire} {n ready issued newer next : Nat}

theorem initial (n) : ({} : Wire).Sound n 0 0 :=
  ⟨Nat.le_refl _,.nil _,.nil _,fun _ => rfl⟩

theorem Grows.refl (x : Wire) : x.Grows x := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Sound.step (v : x.Sound n ready issued) (op : WireOp) :
    (x.attempt n ready op).Sound n ready issued ∧ x.Grows (x.attempt n ready op) := by
  cases op with
  | rest => exact ⟨v,Grows.refl _⟩
  | submit obs =>
    simp only [attempt]
    split
    · rename_i allowed
      have size : x.sent < min (x.sent+2) (min obs ready) := by omega
      refine ⟨⟨?_,v.data.append size,v.grants,?_⟩,
        ⟨Nat.le_of_lt size,Nat.le_refl _,Nat.le_refl _⟩⟩
      · change min (x.sent+2) (min obs ready) ≤ ready; omega
      · change min (x.sent+2) (min obs ready) < n → min (x.sent+2) (min obs ready) % 2 = 0
        have := v.aligned
        omega
    · exact ⟨v,Grows.refl _⟩
  | deliver =>
    simp only [attempt]
    cases h : x.data with
    | nil => exact ⟨v,Grows.refl _⟩
    | cons i xs =>
      have q := v.data
      rw [h] at q
      cases q with
      | cons lt rest =>
        exact ⟨⟨v.bound,rest,v.grants,v.aligned⟩,⟨Nat.le_refl _,Nat.le_of_lt lt,Nat.le_refl _⟩⟩
  | apply =>
    simp only [attempt]
    cases h : x.grants with
    | nil => exact ⟨v,Grows.refl _⟩
    | cons i xs =>
      have q := v.grants
      rw [h] at q
      cases q with
      | cons lt rest =>
        exact ⟨⟨v.bound,v.data,rest,v.aligned⟩,⟨Nat.le_refl _,Nat.le_refl _,Nat.le_of_lt lt⟩⟩

theorem Sound.credit (v : x.Sound n ready issued) (m : ready ≤ newer) (le : issued ≤ next) :
    (x.credit issued next).Sound n newer next := by
  unfold Wire.credit
  split
  · rename_i delta
    exact ⟨Nat.le_trans v.bound m,v.data,v.grants.append delta,v.aligned⟩
  · rename_i same
    have eq := Nat.le_antisymm le (Nat.le_of_not_gt same)
    subst next
    exact ⟨Nat.le_trans v.bound m,v.data,v.grants,v.aligned⟩

/-- Offset plus message length fits even for a final singleton. -/
theorem Sound.submission (v : x.Sound n ready issued) (limit : ready ≤ n)
    (obs : Nat) (sent : x.sent < (x.attempt n ready (.submit obs)).sent) :
    let endPos := (x.attempt n ready (.submit obs)).sent
    x.sent % 4 + (endPos - x.sent) ≤ 4 ∧
    (endPos = x.sent + 2 ∨ (endPos = x.sent + 1 ∧ endPos = n)) := by
  simp only [attempt] at sent ⊢
  split at sent
  · rename_i guard
    rw [ite_eq_left guard]
    change x.sent < min (x.sent+2) (min obs ready) at sent
    change x.sent % 4 + (min (x.sent+2) (min obs ready) - x.sent) ≤ 4 ∧ _
    have aligned := v.aligned (by omega)
    simp only
    omega
  · exact (Nat.lt_irrefl _ sent).elim

theorem sendGrows (readyNow : x.sent < ready ∧ (x.sent + 2 ≤ ready ∨ ready = n)) :
    x.sent < (x.attempt n ready (.submit ready)).sent := by
  simp [attempt,readyNow.1,readyNow.2]; omega

theorem Sound.delivery (v : x.Sound n ready issued) (lag : x.published < x.sent) :
    x.published < (x.attempt n ready .deliver).published := by
  obtain ⟨_,_,h,lt⟩ := v.data.available lag
  simpa [attempt,h] using lt

theorem Sound.application (v : x.Sound n ready issued) (lag : x.applied < issued) :
    x.applied < (x.attempt n ready .apply).applied := by
  obtain ⟨_,_,h,lt⟩ := v.grants.available lag
  simpa [attempt,h] using lt

#assert_proof_axioms Sound.step
#assert_proof_axioms Sound.submission
#assert_proof_axioms Sound.delivery
#assert_proof_axioms Sound.application
end Wire
end Q1.Progress
