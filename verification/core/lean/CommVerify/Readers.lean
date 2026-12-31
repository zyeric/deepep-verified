import CommVerify.Completion

namespace CommVerify.Readers

inductive CreditRule where
  | minimum | maximum | roundUp | roundDown
  deriving DecidableEq, Repr

/-- Reports and retirement flags have one writer per reader. The coordinator's
cursor names the next reader, with a separate step for its head load. -/
structure Credit (readers : Nat) where
  reported : Fin readers → Nat := fun _ => 0
  retired : Fin readers → Bool := fun _ => false
  head : Nat := 0
  cursor : Nat := 0
  readingHead : Bool := false
  sample : Option Nat := none
  stopped : Bool := false

inductive Observation where
  | retired (value : Bool)
  | head (value : Nat)
  | finish
  deriving DecidableEq, Repr

namespace Credit

variable {readers : Nat}

def report (c : Credit readers) (r : Fin readers) (completed : Nat) : Option (Credit readers) :=
  if c.retired r = false ∧ c.reported r < completed then
    some { c with reported := Completion.bind c.reported r completed }
  else none

def retire (c : Credit readers) (r : Fin readers) (ended : Bool) : Option (Credit readers) :=
  if ended = true ∧ c.retired r = false then
    some { c with retired := Completion.bind c.retired r true }
  else none

def merge (rule : CreditRule) (sample : Option Nat) (head : Nat) : Nat :=
  match sample with
  | none => head
  | some old => if rule = .maximum then max old head else min old head

def commitHead (rule : CreditRule) (chunk old sample : Nat) : Nat :=
  if chunk ≤ sample - old then
    match rule with
    | .roundUp => (sample + chunk - 1) / chunk * chunk
    | .roundDown => sample / chunk * chunk
    | _ => sample
  else old

def currentObservation (c : Credit readers) : Observation :=
  if h : c.cursor < readers then
    if c.readingHead then .head (c.reported ⟨c.cursor, h⟩)
    else .retired (c.retired ⟨c.cursor, h⟩)
  else .finish

/-- Separate samples can be stale. An observed `true` retirement requires the
flag to have been set. A reported value may be any number at most the current
report, an overapproximation of values written to a monotone report cell. -/
def coordinate (c : Credit readers) (rule : CreditRule) (chunk : Nat)
    (observation : Observation) : Option (Credit readers) :=
  if c.stopped then none else
  match observation with
  | .retired value =>
      if h : c.cursor < readers then
        if c.readingHead then none
        else if value then
          if c.retired ⟨c.cursor, h⟩ then some { c with cursor := c.cursor + 1 } else none
        else some { c with readingHead := true }
      else none
  | .head value =>
      if h : c.cursor < readers then
        if c.readingHead = true ∧ value ≤ c.reported ⟨c.cursor, h⟩ then
          some { c with
            cursor := c.cursor + 1
            readingHead := false
            sample := some (merge rule c.sample value) }
        else none
      else none
  | .finish =>
      if c.cursor = readers ∧ c.readingHead = false then
        match c.sample with
        | none => some { c with stopped := true }
        | some observed => some { c with
            head := commitHead rule chunk c.head observed
            cursor := 0
            sample := none }
      else none

/-- `done r` is the caller's contiguous prefix of input positions whose last
required access has finished. A partial scan bounds every reader already
visited, including any reader skipped because its retirement was observed. -/
structure Sound (c : Credit readers) (count : Nat) (done : Fin readers → Nat) : Prop where
  doneBound : ∀ r, done r ≤ count
  reportBound : ∀ r, c.reported r ≤ done r
  retiredAtEnd : ∀ r, c.retired r = true → done r = count
  headBound : ∀ r, c.head ≤ done r
  cursorBound : c.cursor ≤ readers
  pendingBound : c.readingHead = true → c.cursor < readers
  sampleBound : ∀ m, c.sample = some m → m ≤ count ∧ ∀ r, r.val < c.cursor → m ≤ done r
  emptyScan : c.sample = none → ∀ r, r.val < c.cursor → c.retired r = true
  exitAtEnd : c.stopped = true → ∀ r, done r = count

theorem sound_initial (count : Nat) :
    Sound ({} : Credit readers) count (fun _ => 0) := by
  constructor <;> simp

theorem Sound.advance {c : Credit readers} {count : Nat} {done next : Fin readers → Nat}
    (h : c.Sound count done) (grows : ∀ r, done r ≤ next r) (bounded : ∀ r, next r ≤ count) :
    c.Sound count next := by
  exact { h with
    doneBound := bounded
    reportBound := fun r => Nat.le_trans (h.reportBound r) (grows r)
    retiredAtEnd := fun r hr => Nat.le_antisymm (bounded r) ((h.retiredAtEnd r hr) ▸ grows r)
    headBound := fun r => Nat.le_trans (h.headBound r) (grows r)
    sampleBound := fun m hm => ⟨(h.sampleBound m hm).1,
      fun r hr => Nat.le_trans ((h.sampleBound m hm).2 r hr) (grows r)⟩
    exitAtEnd := fun hs r => Nat.le_antisymm (bounded r) ((h.exitAtEnd hs r) ▸ grows r) }

theorem Sound.report {c next : Credit readers} {count : Nat} {done : Fin readers → Nat}
    (h : c.Sound count done) {r : Fin readers} {completed : Nat}
    (safe : completed ≤ done r) (edge : c.report r completed = some next) : next.Sound count done := by
  unfold Credit.report at edge
  split at edge
  · cases edge
    refine { h with reportBound := ?_ }
    intro other
    by_cases eq : other = r
    · subst other
      simpa using safe
    · simpa [Completion.bind, eq] using h.reportBound other
  · simp at edge

theorem Sound.retire {c next : Credit readers} {count : Nat} {done : Fin readers → Nat}
    (h : c.Sound count done) {r : Fin readers} {ended : Bool}
    (safe : ended = true → done r = count) (edge : c.retire r ended = some next) :
    next.Sound count done := by
  unfold Credit.retire at edge
  split at edge
  · rename_i enabled
    cases edge
    refine { h with retiredAtEnd := ?_, emptyScan := ?_ }
    · intro other hr
      by_cases eq : other = r
      · subst other
        exact safe enabled.1
      · exact h.retiredAtEnd other (by simpa [Completion.bind, eq] using hr)
    · intro hn other visited
      by_cases eq : other = r
      · subst other
        simp
      · simpa [Completion.bind, eq] using h.emptyScan hn other visited
  · simp at edge

theorem commitHead_minimum_mono {chunk old sample : Nat} (positive : 0 < chunk) :
    old ≤ commitHead .minimum chunk old sample := by
  simp only [commitHead]
  split <;> omega

theorem commitHead_minimum_whole_delta {chunk old sample : Nat}
    (advanced : old < commitHead .minimum chunk old sample) :
    commitHead .minimum chunk old sample = sample ∧ chunk ≤ sample - old := by
  simp only [commitHead] at advanced ⊢
  split <;> simp_all

theorem Sound.coordinate {c next : Credit readers} {count chunk : Nat}
    {done : Fin readers → Nat} (h : c.Sound count done) (positive : 0 < chunk)
    {observed : Observation} (edge : c.coordinate .minimum chunk observed = some next) :
    next.Sound count done ∧ c.head ≤ next.head := by
  by_cases stopped : c.stopped = true
  · simp [Credit.coordinate, stopped] at edge
  cases observed with
  | retired value =>
    cases value with
    | false =>
      simp only [Credit.coordinate, Bool.false_eq_true, ite_false] at edge
      rw [ite_eq_right stopped] at edge
      split at edge
      · rename_i cursor
        split at edge
        · simp at edge
        · cases edge
          exact ⟨{ h with pendingBound := fun _ => cursor }, Nat.le_refl _⟩
      · simp at edge
    | true =>
      simp only [Credit.coordinate, ite_true] at edge
      rw [ite_eq_right stopped] at edge
      split at edge
      · rename_i cursor
        split at edge
        · simp at edge
        · rename_i enabled
          split at edge
          · rename_i observedTrue
            cases edge
            refine ⟨{ h with
              cursorBound := by change c.cursor + 1 ≤ readers; omega
              pendingBound := by simp [enabled]
              sampleBound := ?_
              emptyScan := ?_ }, Nat.le_refl _⟩
            · intro m hm
              obtain ⟨bounded, earlier⟩ := h.sampleBound m hm
              refine ⟨bounded, fun r visited => ?_⟩
              change r.val < c.cursor + 1 at visited
              by_cases last : r.val = c.cursor
              · have eq : r = ⟨c.cursor, cursor⟩ := Fin.ext last
                have atEnd := h.retiredAtEnd _ observedTrue
                simpa [eq, atEnd] using bounded
              · exact earlier r (by omega)
            · intro hm r visited
              change r.val < c.cursor + 1 at visited
              by_cases last : r.val = c.cursor
              · have eq : r = ⟨c.cursor, cursor⟩ := Fin.ext last
                simpa [eq] using observedTrue
              · exact h.emptyScan hm r (by omega)
          · simp at edge
      · simp at edge
  | head value =>
    simp only [Credit.coordinate] at edge
    rw [ite_eq_right stopped] at edge
    split at edge
    · rename_i cursor
      split at edge
      · rename_i enabled
        cases edge
        have leDone := Nat.le_trans enabled.2 (h.reportBound ⟨c.cursor, cursor⟩)
        have leCount := Nat.le_trans leDone (h.doneBound ⟨c.cursor, cursor⟩)
        refine ⟨{ h with
          cursorBound := by change c.cursor + 1 ≤ readers; omega
          pendingBound := by simp
          sampleBound := ?_
          emptyScan := by simp }, Nat.le_refl _⟩
        intro m hm
        simp at hm
        subst m
        have leValue : merge .minimum c.sample value ≤ value := by
          cases c.sample with
          | none => exact Nat.le_refl _
          | some _ => exact Nat.min_le_right _ _
        refine ⟨Nat.le_trans leValue leCount, fun r visited => ?_⟩
        change r.val < c.cursor + 1 at visited
        by_cases last : r.val = c.cursor
        · have eq : r = ⟨c.cursor, cursor⟩ := Fin.ext last
          rw [eq]
          exact Nat.le_trans leValue leDone
        · have earlier : r.val < c.cursor := by omega
          cases hs : c.sample with
          | none =>
            rw [h.retiredAtEnd r (h.emptyScan hs r earlier)]
            exact leCount
          | some old =>
            exact Nat.le_trans (Nat.min_le_left _ _) ((h.sampleBound old hs).2 r earlier)
      · simp at edge
    · simp at edge
  | finish =>
    simp only [Credit.coordinate] at edge
    rw [ite_eq_right stopped] at edge
    split at edge
    · rename_i ready
      split at edge
      · rename_i empty
        cases edge
        refine ⟨{ h with exitAtEnd := fun _ r => ?_ }, Nat.le_refl _⟩
        exact h.retiredAtEnd r (h.emptyScan empty r (by rw [ready.1]; exact r.isLt))
      · rename_i m sampled
        cases edge
        refine ⟨{ h with
          cursorBound := Nat.zero_le _
          pendingBound := by simp [ready.2]
          headBound := ?_
          sampleBound := by simp
          emptyScan := by simp }, commitHead_minimum_mono positive⟩
        intro r
        have mBound := (h.sampleBound m sampled).2 r (by rw [ready.1]; exact r.isLt)
        simp only [commitHead]
        split
        · exact mBound
        · exact h.headBound r
    · simp at edge

end Credit

/-- The largest prefix bounded by the input cursor and by every input
ordinal whose required wait is still outstanding. -/
def beforePending (cursor : Nat) (pending : List Nat) : Nat := pending.foldl min cursor

theorem le_beforePending_iff {candidate cursor : Nat} {pending : List Nat} :
    candidate ≤ beforePending cursor pending ↔
      candidate ≤ cursor ∧ ∀ i ∈ pending, candidate ≤ i := by
  induction pending generalizing cursor with
  | nil => simp [beforePending]
  | cons first rest ih =>
    change candidate ≤ beforePending (min cursor first) rest ↔ _
    rw [ih]
    constructor
    · intro ⟨bound, remaining⟩
      refine ⟨Nat.le_trans bound (Nat.min_le_left _ _), fun i atPending => ?_⟩
      rcases List.mem_cons.mp atPending with equal | later
      · subst i
        exact Nat.le_trans bound (Nat.min_le_right _ _)
      · exact remaining i later
    · intro ⟨bound, allPending⟩
      exact ⟨Nat.le_min.mpr ⟨bound, allPending first (by simp)⟩,
        fun i remaining => allPending i (List.mem_cons_of_mem _ remaining)⟩

theorem beforePending_le_cursor (cursor : Nat) (pending : List Nat) :
    beforePending cursor pending ≤ cursor := (le_beforePending_iff.mp (Nat.le_refl _)).1

theorem beforePending_eq_first {cursor first : Nat} {rest : List Nat}
    (ordered : ∀ i ∈ rest, first ≤ i) : beforePending cursor (first :: rest) = min cursor first := by
  apply Nat.le_antisymm
  · obtain ⟨bound, pending⟩ := le_beforePending_iff.mp
      (Nat.le_refl (beforePending cursor (first :: rest)))
    exact Nat.le_min.mpr ⟨bound, pending first (by simp)⟩
  · refine le_beforePending_iff.mpr ⟨Nat.min_le_left _ _, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with equal | later
    · subst i
      exact Nat.min_le_right _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ordered i later)

/-- Same-slot reuse across any number of wraps. The writer's successful poll
uses the head it actually observed, which may lag the committed head. -/
theorem previousAtSlot_lt_credit {capacity old next observed : Nat}
    (earlier : old < next) (slot : old % capacity = next % capacity)
    (room : next - observed < capacity) : old < observed := by
  have nextParts := Nat.mod_add_div next capacity
  have oldParts := Nat.mod_add_div old capacity
  rw [slot] at oldParts
  have divLt : old / capacity < next / capacity := by
    by_cases h : old / capacity < next / capacity
    · exact h
    · have mulLe := Nat.mul_le_mul_left capacity (Nat.le_of_not_gt h)
      omega
  have gap := Nat.mul_le_mul_left capacity divLt
  change capacity * (old / capacity + 1) ≤ capacity * (next / capacity) at gap
  rw [Nat.mul_succ] at gap
  omega

end CommVerify.Readers
