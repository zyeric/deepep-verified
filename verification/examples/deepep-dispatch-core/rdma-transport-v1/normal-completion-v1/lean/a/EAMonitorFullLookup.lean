import EARead

/-! Value-to-cut lookup for one monotone natural-valued word.
A new binding is inserted only at a change of value. An unchanged value
keeps its first cut. A jump creates no binding for skipped levels. -/
namespace Q1.Progress.Evening.Monitor.AllWords

abbrev Entries := List (Nat × Nat)

def insert (xs : Entries) (old new atCut : Nat) : Entries :=
  if old = new then xs else (new,atCut) :: xs

def history (f : Nat → Nat) : Nat → Entries
  | 0 => [(f 0,0)]
  | i+1 => insert (history f i) (f i) (f (i+1)) (i+1)

def Earliest (f : Nat → Nat) (i value j : Nat) :=
  j ≤ i ∧ f j = value ∧ ∀ k, k < j → f k < value

theorem preserved (xs : Entries) (old new n value : Nat)
    (miss : ¬(old ≠ new ∧ value = new)) :
    (insert xs old new n).lookup value = xs.lookup value := by
  by_cases eq : old = new
  · rw [insert,ite_eq_left eq]
  have off : value ≠ new := fun h => miss ⟨eq,h⟩
  rw [insert,ite_eq_right eq,List.lookup_cons,beq_eq_false_iff_ne.mpr off]

variable {f : Nat → Nat}

theorem record_iff (mono : ∀ i j, i ≤ j → f i ≤ f j) (n value j : Nat) :
    (history f n).lookup value = some j ↔ Earliest f n value j := by
  induction n with
  | zero =>
    by_cases hit : value = f 0
    · subst value
      rw [history,List.lookup_cons_self,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _,rfl,fun k lt => False.elim (Nat.not_lt_zero k lt)⟩
      exact fun h => (Nat.eq_zero_of_le_zero h.1).symm
    constructor
    · intro h
      rw [history,List.lookup_cons,beq_eq_false_iff_ne.mpr hit] at h
      change (none : Option Nat) = some j at h
      contradiction
    · rintro ⟨le,eq,_⟩
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact False.elim (hit eq.symm)
  | succ n ih =>
    have step := mono n (n+1) (Nat.le_succ _)
    by_cases found : f n ≠ f (n+1) ∧ value = f (n+1)
    · obtain ⟨inc,eq⟩ := found
      subst value
      rw [history,insert,ite_eq_right inc,List.lookup_cons_self,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _,rfl,fun k lt => Nat.lt_of_le_of_lt
          (mono k n (Nat.le_of_lt_succ lt)) (Nat.lt_of_le_of_ne step inc)⟩
      rintro ⟨le,eq,_⟩
      have later : n < j := by
        apply Nat.lt_of_not_ge
        intro lower
        have back := mono j n lower
        rw [eq] at back
        exact inc (Nat.le_antisymm step back)
      exact Nat.le_antisymm later le
    rw [history,preserved _ _ _ _ _ found,ih]
    constructor
    · exact fun h => ⟨Nat.le_succ_of_le h.1,h.2⟩
    rintro ⟨le,eq,earlier⟩
    refine ⟨?_,eq,earlier⟩
    apply Nat.le_of_not_gt
    intro later
    have last : j = n+1 := by omega
    subst j
    have strict := earlier n (Nat.lt_succ_self _)
    exact found ⟨fun flat => Nat.ne_of_lt strict (flat.trans eq),eq.symm⟩

/-- A bound on live bindings per word. Time indices are naturals. -/
theorem size (mono : ∀ i j, i ≤ j → f i ≤ f j) (n) :
    (history f n).length + f 0 ≤ f n + 1 := by
  induction n with
  | zero =>
    change 1 + f 0 ≤ f 0 + 1
    exact Nat.le_of_eq (Nat.add_comm 1 (f 0))
  | succ i ih =>
    have step := mono i (i+1) (Nat.le_succ _)
    rw [history,insert]
    split
    · omega
    · rw [List.length_cons]
      omega

variable {a : Input}

def record (u : Run a) (i : Nat) (w : Word) :=
  history (fun t => w.value (u.cut t)) i

theorem query_iff (u : Run a) (i : Nat) (w : Word) (lane : L) (j : Nat) :
    (record u i w).lookup (u.values i w lane) = some j ↔ Birth u i w lane j := by
  have mono (j k : Nat) (le : j ≤ k) := Evening.monotone u w le
  unfold record
  rw [record_iff (f := fun t => w.value (u.cut t)) mono]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.earlier,h.value,h.first⟩⟩

theorem exists_iff (u : Run a) (i : Nat) (w : Word) (lane : L) :
    ((record u i w).lookup (u.values i w lane)).isSome = true ↔ Origin u i w lane := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨j,eq⟩
    have h := (query_iff u i w lane j).mp eq
    exact ⟨j,h.earlier,h.value⟩
  intro ok
  obtain ⟨j,h⟩ := ok.birth
  exact ⟨j,(query_iff u i w lane j).mpr h⟩

#assert_proof_axioms preserved
#assert_proof_axioms record_iff
#assert_proof_axioms size
#assert_proof_axioms query_iff
#assert_proof_axioms exists_iff
end Q1.Progress.Evening.Monitor.AllWords
