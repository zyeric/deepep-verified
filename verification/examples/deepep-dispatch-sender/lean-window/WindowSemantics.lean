import DeepEPSenderWindow

namespace DeepEPWindow32

abbrev Bitmap := BitVec 32

/-- CUDA `__ffs` counts from one and returns zero for a zero input. The argument
is the 32-bit complement in the sender. -/
def ffs (x : Bitmap) : Nat := if x = 0#32 then 0 else x.ctz.toNat + 1

def advanceCount (bitmap : Bitmap) : Nat :=
  if ~~~bitmap = 0#32 then 32 else ffs (~~~bitmap) - 1

/-- The count is nonnegative by construction. C++ uses the width of the promoted
left operand, here `uint32_t` on the CUDA ABI. `none` identifies an expression
outside the language's defined domain and supplies no resulting bitmap. -/
def originalShift (bitmap : Bitmap) (count : Nat) : Option Bitmap :=
  if count < 32 then some (bitmap >>> count) else none

/-- Reference expression `count == 32 ? 0u : bitmap >> count`.
The only admitted caller supplies `advanceCount`, which is at most 32. -/
def guardedShift (bitmap : Bitmap) (count : Nat) : Bitmap :=
  if count = 32 then 0 else bitmap >>> count

theorem full_iff_complement_zero (bitmap : Bitmap) :
    ~~~bitmap = 0#32 ↔ bitmap = BitVec.allOnes 32 := by
  constructor
  · intro zero
    have complemented := congrArg (fun x : Bitmap => ~~~x) zero
    simpa only [BitVec.not_not, BitVec.not_zero] using complemented
  · intro full
    rw [full, BitVec.not_allOnes]

private theorem count_nonfull (bitmap : Bitmap) (nonzero : ~~~bitmap ≠ 0#32) :
    advanceCount bitmap = (~~~bitmap).ctz.toNat := by
  simp only [advanceCount, ffs, ite_eq_right nonzero, Nat.add_sub_cancel]

private theorem ctz_lt_width {x : Bitmap} (nonzero : x ≠ 0#32) : x.ctz.toNat < 32 := by
  simpa [BitVec.lt_def] using (BitVec.ctz_lt_iff_ne_zero.mpr nonzero)

theorem count_le_width (bitmap : Bitmap) : advanceCount bitmap ≤ 32 := by
  by_cases zero : ~~~bitmap = 0#32
  · simp [advanceCount, zero]
  · rw [count_nonfull bitmap zero]
    exact Nat.le_of_lt (ctz_lt_width zero)

theorem count_eq_width_iff_full (bitmap : Bitmap) :
    advanceCount bitmap = 32 ↔ bitmap = BitVec.allOnes 32 := by
  rw [← full_iff_complement_zero]
  by_cases zero : ~~~bitmap = 0#32
  · simp [advanceCount, zero]
  · rw [count_nonfull bitmap zero]
    exact iff_of_false (Nat.ne_of_lt (ctz_lt_width zero)) zero

theorem bit_before_count (bitmap : Bitmap) {i : Nat} (before : i < advanceCount bitmap) :
    bitmap.getLsbD i = true := by
  have within : i < 32 := Nat.lt_of_lt_of_le before (count_le_width bitmap)
  by_cases zero : ~~~bitmap = 0#32
  · rw [(full_iff_complement_zero bitmap).mp zero, BitVec.getLsbD_allOnes]
    exact decide_eq_true within
  · have small : i < (~~~bitmap).ctz.toNat := by
      rwa [count_nonfull bitmap zero] at before
    have bit := BitVec.getLsbD_false_of_lt_ctz small
    simpa [within] using bit

theorem bit_at_count (bitmap : Bitmap) :
    bitmap.getLsbD (advanceCount bitmap) = false := by
  by_cases zero : ~~~bitmap = 0#32
  · simp [advanceCount, zero]
  · have within := ctz_lt_width zero
    have bit := BitVec.getLsbD_true_ctz_of_ne_zero zero
    rw [count_nonfull bitmap zero]
    simpa [within] using bit

/-- Advance by the maximal contiguous run of completions, even when the run
occupies all 32 bits. Bits beyond the width are the implicit zero sentinel. -/
theorem prefix_iff_count (bitmap : Bitmap) (length : Nat) :
    length ≤ advanceCount bitmap ↔ ∀ i, i < length → bitmap.getLsbD i = true := by
  constructor
  · intro bound i inside
    exact bit_before_count bitmap (Nat.lt_of_lt_of_le inside bound)
  · intro allReady
    by_cases bound : length ≤ advanceCount bitmap
    · exact bound
    · have yes := allReady _ (Nat.lt_of_not_ge bound)
      rw [bit_at_count] at yes
      contradiction

/-- Every count in the mathematical domain has a concrete 32-bit input. -/
theorem count_of_low_ones (count : Nat) (fits : count ≤ 32) :
    advanceCount (BitVec.ofNat 32 (2 ^ count - 1)) = count := by
  let bitmap := BitVec.ofNat 32 (2 ^ count - 1)
  have bit (i : Nat) : bitmap.getLsbD i = decide (i < count) := by
    dsimp only [bitmap]
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases below : i < count
    · simp [below, Nat.lt_of_lt_of_le below fits]
    · simp [below]
  apply Nat.le_antisymm
  · by_cases bound : advanceCount bitmap ≤ count
    · exact bound
    · have yes := bit_before_count bitmap (Nat.lt_of_not_ge bound)
      simp [bit] at yes
  · exact (prefix_iff_count bitmap count).mpr fun i below => by simp [bit, below]

theorem guarded_shift_is_logical (bitmap : Bitmap) (count : Nat) :
    guardedShift bitmap count = bitmap >>> count := by
  by_cases full : count = 32
  · subst count
    simp [guardedShift, BitVec.ushiftRight_eq_zero (by decide : 32 ≤ 32)]
  · simp [guardedShift, full]

theorem guarded_shift_bit (bitmap : Bitmap) (count i : Nat) :
    (guardedShift bitmap count).getLsbD i = bitmap.getLsbD (count + i) := by
  rw [guarded_shift_is_logical, BitVec.getLsbD_ushiftRight]

theorem guarded_shift_defined (bitmap : Bitmap) :
    advanceCount bitmap = 32 ∨ advanceCount bitmap < 32 := by
  have bound := count_le_width bitmap
  omega

theorem original_matches_reference_on_defined_domain (bitmap : Bitmap) :
    originalShift bitmap (advanceCount bitmap) = some (guardedShift bitmap (advanceCount bitmap)) ↔
      bitmap ≠ BitVec.allOnes 32 := by
  have domain : advanceCount bitmap < 32 ↔ bitmap ≠ BitVec.allOnes 32 :=
    (Nat.lt_iff_le_and_ne.trans (and_iff_right (count_le_width bitmap))).trans
      (not_congr (count_eq_width_iff_full bitmap))
  simp [originalShift, guarded_shift_is_logical, domain]

theorem original_undefined_iff_full (bitmap : Bitmap) :
    originalShift bitmap (advanceCount bitmap) = none ↔ bitmap = BitVec.allOnes 32 := by
  have domain : ¬advanceCount bitmap < 32 ↔ bitmap = BitVec.allOnes 32 :=
    (show ¬advanceCount bitmap < 32 ↔ advanceCount bitmap = 32 by
      have bound := count_le_width bitmap
      omega).trans (count_eq_width_iff_full bitmap)
  simp [originalShift, domain]

structure State where
  ready : Nat := 0
  bits : Bitmap := 0
  deriving DecidableEq, Repr

def State.covers (s : State) (ticket : Nat) : Prop :=
  ticket < s.ready ∨ s.bits.getLsbD (ticket - s.ready) = true

def State.toOld (s : State) : DeepEPSenderWindow.Window := ⟨s.ready, s.bits.toNat⟩

/-- Consumes the contiguous run from a post-insertion bitmap. `ready` here uses
unbounded ordinals. The source fixture checks the signed index bounds separately. -/
def advance (s : State) : State :=
  let count := advanceCount s.bits
  ⟨s.ready + count, guardedShift s.bits count⟩

theorem advance_distance (s : State) : (advance s).ready - s.ready = advanceCount s.bits := by
  simp [advance]

theorem advance_remaining (s : State) (i : Nat) :
    (advance s).bits.getLsbD i = s.bits.getLsbD (advanceCount s.bits + i) :=
  guarded_shift_bit _ _ _

theorem advance_stops (s : State) : (advance s).bits.getLsbD 0 = false := by
  rw [advance_remaining, Nat.add_zero, bit_at_count]

theorem advance_covers (s : State) (ticket : Nat) : (advance s).covers ticket ↔ s.covers ticket := by
  by_cases before : ticket < s.ready
  · have also : ticket < (advance s).ready := by
      simp only [advance] at *
      omega
    simp [State.covers, before, also]
  · by_cases within : ticket < (advance s).ready
    · have lower : ticket - s.ready < advanceCount s.bits := by
        simp only [advance] at within
        omega
      simp [State.covers, within, bit_before_count s.bits lower]
    · have index : advanceCount s.bits + (ticket - (advance s).ready) = ticket - s.ready := by
        simp only [advance] at *
        omega
      simp [State.covers, before, within, advance_remaining, index]

theorem advance_maximal_prefix (s : State) (past : Nat) :
    past ≤ (advance s).ready ↔ ∀ ticket, ticket < past → s.covers ticket := by
  constructor
  · intro bound ticket within
    exact (advance_covers s ticket).mp (.inl (Nat.lt_of_lt_of_le within bound))
  · intro allReady
    by_cases bound : past ≤ (advance s).ready
    · exact bound
    · have endpoint := (advance_covers s (advance s).ready).mpr (allReady _ (Nat.lt_of_not_ge bound))
      simp only [State.covers, Nat.lt_irrefl, false_or, Nat.sub_self, advance_stops] at endpoint
      contradiction

theorem covers_toOld (s : State) (ticket : Nat) : s.toOld.covers ticket ↔ s.covers ticket := by
  rfl

private theorem old_state_eq_of_covers_and_hole {a b : DeepEPSenderWindow.Window}
    (ahole : a.bits.testBit 0 = false) (bhole : b.bits.testBit 0 = false)
    (same : ∀ ticket, a.covers ticket ↔ b.covers ticket) : a = b := by
  have tail : a.ready = b.ready := by
    rcases Nat.lt_trichotomy a.ready b.ready with ab | equal | ba
    · have impossible := (same a.ready).mpr (.inl ab)
      simp [DeepEPSenderWindow.Window.covers, ahole] at impossible
    · exact equal
    · have impossible := (same b.ready).mp (.inl ba)
      simp [DeepEPSenderWindow.Window.covers, bhole] at impossible
  have bits : a.bits = b.bits := by
    apply Nat.eq_of_testBit_eq
    intro i
    have equiv := same (a.ready + i)
    have after : ¬a.ready + i < a.ready := by omega
    simp only [DeepEPSenderWindow.Window.covers, ← tail, Nat.add_sub_cancel_left, after,
      false_or] at equiv
    exact Bool.eq_iff_iff.mpr equiv
  cases a
  cases b
  simp_all

/-- One checked single-shift step equals the established repeated drain. -/
theorem advance_eq_old_drain (s : State) :
    (advance s).toOld = DeepEPSenderWindow.drain 32 s.toOld := by
  apply old_state_eq_of_covers_and_hole
  · exact advance_stops s
  · apply DeepEPSenderWindow.drain_ends_at_hole
    intro i outside
    change s.bits.getLsbD i = false
    simp [outside]
  · intro ticket
    rw [DeepEPSenderWindow.drain_covers, covers_toOld, covers_toOld, advance_covers]

def State.insert (s : State) (ticket : Nat) : State :=
  {s with bits := s.bits ||| ((1 : Bitmap) <<< (ticket - s.ready))}

/-- Sender report after the lock and payload join. This projection admits only
nonnegative in-window offsets. The source waits when the offset is too large. -/
def referenceReport (s : State) (ticket : Nat) : Option State :=
  if s.ready ≤ ticket ∧ ticket - s.ready < 32 then
    let withBit := s.insert ticket
    some (if ticket = s.ready then advance withBit else withBit)
  else none

/-- The source arithmetic projection returns a poststate for admitted offsets
only when every executed shift is defined. `ready` uses mathematical ordinals.
CUDA source correspondence additionally requires representable signed indices
and tail addition. -/
def originalReport (s : State) (ticket : Nat) : Option State :=
  if s.ready ≤ ticket ∧ ticket - s.ready < 32 then
    let withBit := s.insert ticket
    if ticket = s.ready then
      let count := advanceCount withBit.bits
      (originalShift withBit.bits count).map (fun bits => ⟨s.ready + count, bits⟩)
    else some withBit
  else none

theorem originalReport_matches_reference {s : State} {ticket : Nat}
    (defined : ticket ≠ s.ready ∨ (s.insert ticket).bits ≠ BitVec.allOnes 32) :
    originalReport s ticket = referenceReport s ticket := by
  by_cases admitted : s.ready ≤ ticket ∧ ticket - s.ready < 32
  · simp only [originalReport, referenceReport, ite_eq_left admitted]
    by_cases atReady : ticket = s.ready
    · have word := defined.resolve_left (not_not_intro atReady)
      simp only [ite_eq_left atReady, (original_matches_reference_on_defined_domain _).mpr word,
        advance, Option.map_some]
      rfl
    · simp [atReady]
  · simp [originalReport, referenceReport, admitted]

theorem originalReport_undefined_iff {s : State} {ticket : Nat}
    (admitted : s.ready ≤ ticket ∧ ticket - s.ready < 32) :
    originalReport s ticket = none ↔ ticket = s.ready ∧ (s.insert ticket).bits = BitVec.allOnes 32 := by
  simp only [originalReport, ite_eq_left admitted]
  by_cases atReady : ticket = s.ready
  · simp [atReady, original_undefined_iff_full, State.insert]
  · simp [atReady]

private theorem insert_eq_old (s : State) (ticket : Nat) (within : ticket - s.ready < 32) :
    (s.insert ticket).toOld = s.toOld.insert ticket := by
  simp [State.insert, State.toOld, DeepEPSenderWindow.Window.insert, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) within)]

theorem referenceReport_eq_old (s : State) (ticket : Nat) (hole : s.bits.getLsbD 0 = false) :
    (referenceReport s ticket).map State.toOld = DeepEPSenderWindow.report 32 s.toOld ticket := by
  unfold referenceReport DeepEPSenderWindow.report
  by_cases admitted : s.ready ≤ ticket ∧ ticket - s.ready < 32
  · have oldAdmitted : s.toOld.ready ≤ ticket ∧ ticket - s.toOld.ready < 32 := admitted
    simp only [ite_eq_left admitted, ite_eq_left oldAdmitted, Option.map_some]
    by_cases atReady : ticket = s.ready
    · simp only [ite_eq_left atReady, advance_eq_old_drain]
      rw [insert_eq_old]
      omega
    · have off : ¬ticket - s.ready = 0 := by omega
      have stillHole : (s.toOld.insert ticket).bits.testBit 0 = false := by
        have low : s.bits.toNat.testBit 0 = false := hole
        change (s.bits.toNat ||| 2 ^ (ticket - s.ready)).testBit 0 = false
        simp only [Nat.testBit_or, low, Nat.testBit_two_pow, off, decide_false, Bool.false_or]
      have oldStays : DeepEPSenderWindow.drain 32 (s.toOld.insert ticket) = s.toOld.insert ticket := by
        rw [show 32 = 31 + 1 by decide, DeepEPSenderWindow.drain]
        simp [stillHole]
      simp [atReady, oldStays, insert_eq_old s ticket admitted.2]
  · have oldDisabled : ¬(s.toOld.ready ≤ ticket ∧ ticket - s.toOld.ready < 32) := admitted
    simp [admitted, oldDisabled]

private theorem referenceReport_old_edge {s next : State} {ticket : Nat}
    (hole : s.bits.getLsbD 0 = false) (edge : referenceReport s ticket = some next) :
    DeepEPSenderWindow.report 32 s.toOld ticket = some next.toOld := by
  rw [← referenceReport_eq_old s ticket hole, edge, Option.map_some]

theorem referenceReport_covers_exactly {s next : State} {ticket : Nat}
    (hole : s.bits.getLsbD 0 = false) (edge : referenceReport s ticket = some next) (q : Nat) :
    next.covers q ↔ s.covers q ∨ q = ticket := by
  simpa only [covers_toOld] using DeepEPSenderWindow.report_covers_exactly (referenceReport_old_edge hole edge) q

theorem referenceReport_preserves_hole {s next : State} {ticket : Nat}
    (hole : s.bits.getLsbD 0 = false) (edge : referenceReport s ticket = some next) :
    next.bits.getLsbD 0 = false := by
  apply DeepEPSenderWindow.report_ends_at_hole (w := s.toOld) (next := next.toOld) _
    (referenceReport_old_edge hole edge)
  intro i outside
  change s.bits.getLsbD i = false
  simp [outside]

theorem originalReport_agrees_on_short_stream {s next : State} {ticket total : Nat}
    (hole : s.bits.getLsbD 0 = false) (short : total < 32)
    (existing : ∀ q, s.covers q → q < total) (inStream : ticket < total)
    (edge : referenceReport s ticket = some next) : originalReport s ticket = some next := by
  have oldEdge := referenceReport_old_edge hole edge
  have oldCoverage : ∀ q, s.toOld.covers q → q < total := fun q inside =>
    existing q ((covers_toOld s q).mp inside)
  have small := DeepEPSenderWindow.shift_count_lt_word_of_short_stream short oldEdge oldCoverage inStream
  rw [← edge]
  apply originalReport_matches_reference
  by_cases atReady : ticket = s.ready
  · apply Or.inr
    intro full
    have advanced : advance (s.insert ticket) = next := by
      simpa [referenceReport, atReady] using edge
    have delta := advance_distance (s.insert ticket)
    rw [advanced, (count_eq_width_iff_full _).mpr full] at delta
    change next.ready - s.ready = 32 at delta
    change next.ready - s.ready < 32 at small
    omega
  · exact Or.inl atReady

/-- Altering the reference shift to mask the count would leave 32 false pending
records after advancing the full prefix. -/
theorem masked_shift_counterexample :
    let full := BitVec.allOnes 32
    let count := advanceCount full
    guardedShift full count = 0 ∧ (full >>> (count % 32)).getLsbD 0 = true := by
  decide

set_option maxRecDepth 2048 in
/-- Tickets 0, 1 and 3 are marked. A popcount of three would advance across
ticket 2 and also remove the genuine pending completion at ticket 3. -/
theorem popcount_counterexample :
    let bitmap : Bitmap := 11
    let popcount := (List.range 32).countP bitmap.getLsbD
    advanceCount bitmap = 2 ∧ popcount = 3 ∧ bitmap.getLsbD 2 = false ∧
      (guardedShift bitmap (advanceCount bitmap)).getLsbD 1 = true ∧
      (bitmap >>> popcount).getLsbD 1 = false := by
  decide

#assert_proof_axioms full_iff_complement_zero
#assert_proof_axioms count_nonfull
#assert_proof_axioms ctz_lt_width
#assert_proof_axioms count_le_width
#assert_proof_axioms count_eq_width_iff_full
#assert_proof_axioms bit_before_count
#assert_proof_axioms bit_at_count
#assert_proof_axioms prefix_iff_count
#assert_proof_axioms count_of_low_ones
#assert_proof_axioms guarded_shift_is_logical
#assert_proof_axioms guarded_shift_bit
#assert_proof_axioms guarded_shift_defined
#assert_proof_axioms original_matches_reference_on_defined_domain
#assert_proof_axioms original_undefined_iff_full
#assert_proof_axioms advance_distance
#assert_proof_axioms advance_remaining
#assert_proof_axioms advance_stops
#assert_proof_axioms advance_covers
#assert_proof_axioms advance_maximal_prefix
#assert_proof_axioms covers_toOld
#assert_proof_axioms old_state_eq_of_covers_and_hole
#assert_proof_axioms advance_eq_old_drain
#assert_proof_axioms originalReport_matches_reference
#assert_proof_axioms originalReport_undefined_iff
#assert_proof_axioms insert_eq_old
#assert_proof_axioms referenceReport_eq_old
#assert_proof_axioms referenceReport_old_edge
#assert_proof_axioms referenceReport_covers_exactly
#assert_proof_axioms referenceReport_preserves_hole
#assert_proof_axioms originalReport_agrees_on_short_stream
#assert_proof_axioms masked_shift_counterexample
#assert_proof_axioms popcount_counterexample

end DeepEPWindow32
