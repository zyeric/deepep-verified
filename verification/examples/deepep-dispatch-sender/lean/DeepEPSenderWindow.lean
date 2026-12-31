import CommVerify.ProofAudit

namespace DeepEPSenderWindow

/-- `ready` is the contiguous ready tail. Bit `i` records completion of ticket
`ready + i`. The width is an input to the report operation. -/
structure Window where
  ready : Nat := 0
  bits : Nat := 0
  deriving DecidableEq, Repr

def Window.covers (w : Window) (ticket : Nat) : Prop :=
  ticket < w.ready ∨ w.bits.testBit (ticket - w.ready) = true

def Window.insert (w : Window) (ticket : Nat) : Window :=
  { w with bits := w.bits ||| (2 ^ (ticket - w.ready)) }

def Window.shift (w : Window) : Window := ⟨w.ready + 1, w.bits >>> 1⟩

/-- Consumer-visible advance stops at the first zero bit. Fuel equal to the
word width implements the Python drain loop on words within that width. -/
def drain : Nat → Window → Window
  | 0, w => w
  | fuel + 1, w => if w.bits.testBit 0 then drain fuel w.shift else w

def report (width : Nat) (w : Window) (ticket : Nat) : Option Window :=
  if w.ready ≤ ticket ∧ ticket - w.ready < width then some (drain width (w.insert ticket)) else none

theorem Window.covers_shift (w : Window) (low : w.bits.testBit 0 = true) (q : Nat) :
    w.shift.covers q ↔ w.covers q := by
  by_cases before : q < w.ready
  · have also : q < w.ready + 1 := by omega
    simp [Window.covers, Window.shift, before, also]
  · by_cases next : q = w.ready
    · subst q
      simp [Window.covers, Window.shift, low]
    · have after : ¬ q < w.ready + 1 := by omega
      have index : 1 + (q - (w.ready + 1)) = q - w.ready := by omega
      simp [Window.covers, Window.shift, before, after, Nat.testBit_shiftRight, index]

theorem drain_covers (fuel : Nat) (w : Window) (q : Nat) :
    (drain fuel w).covers q ↔ w.covers q := by
  induction fuel generalizing w with
  | zero => rfl
  | succ fuel ih =>
    simp only [drain]
    split
    · rename_i low
      rw [ih, w.covers_shift low]
    · rfl

theorem Window.covers_insert (w : Window) {ticket : Nat} (inWindow : w.ready ≤ ticket) (q : Nat) :
    (w.insert ticket).covers q ↔ w.covers q ∨ q = ticket := by
  by_cases before : q < w.ready
  · simp [Window.insert, Window.covers, before]
  · have same : ticket - w.ready = q - w.ready ↔ q = ticket := by omega
    simp [Window.insert, Window.covers, before, Nat.testBit_two_pow, same]

/-- No accepted report can finish a missing earlier ticket or lose a previous
report. This statement accounts for both below-tail and still-window tickets. -/
theorem report_covers_exactly {width ticket : Nat} {w next : Window}
    (edge : report width w ticket = some next) (q : Nat) :
    next.covers q ↔ w.covers q ∨ q = ticket := by
  unfold report at edge
  split at edge
  · rename_i enabled
    cases edge
    rw [drain_covers, w.covers_insert enabled.1]
  · simp at edge

theorem drain_ends_at_hole (fuel : Nat) (w : Window)
    (width : ∀ i, fuel ≤ i → w.bits.testBit i = false) : (drain fuel w).bits.testBit 0 = false := by
  induction fuel generalizing w with
  | zero => exact width 0 (Nat.le_refl _)
  | succ fuel ih =>
    simp only [drain]
    split
    · apply ih
      intro i hi
      change (w.bits >>> 1).testBit i = false
      rw [Nat.testBit_shiftRight]
      exact width _ (by omega)
    · rename_i low
      cases bit : w.bits.testBit 0 <;> simp_all

theorem report_ends_at_hole {width ticket : Nat} {w next : Window}
    (widthBound : ∀ i, width ≤ i → w.bits.testBit i = false)
    (edge : report width w ticket = some next) : next.bits.testBit 0 = false := by
  unfold report at edge
  split at edge
  · rename_i enabled
    cases edge
    apply drain_ends_at_hole
    intro i hi
    have different : ticket - w.ready ≠ i := by omega
    simp [Window.insert, widthBound i hi, Nat.testBit_two_pow_of_ne different]
  · simp at edge

/-- Callers establish the concrete pack-to-report gate. The window theorem
then proves that every ready ticket is packed, including skipped window slots
that became ready only because this report closed an earlier gap. -/
theorem ready_prefix_packed {width ticket : Nat} {w next : Window} {packed : Nat → Prop}
    (existing : ∀ q, w.covers q → packed q) (completed : packed ticket)
    (edge : report width w ticket = some next) : ∀ q, q < next.ready → packed q := by
  intro q ready
  rcases (report_covers_exactly edge q).mp (.inl ready) with old | equal
  · exact existing q old
  · simpa [equal] using completed

theorem prefix_for_issue {w : Window} {observed first past : Nat} {packed : Nat → Prop}
    (readyPacked : ∀ r, r < w.ready → packed r) (acquired : observed ≤ w.ready)
    (withinObserved : past ≤ observed) : ∀ r, first ≤ r → r < past → packed r := by
  intro r _ inside
  exact readyPacked r (by omega)

/-- Fixed joint fixture streams have at most nine routed records. Any ready
advance under that bound shifts by fewer than 32 bits, including when the
old tail occupied a different generation of the circular payload buffer. -/
theorem shift_count_lt_word_of_short_stream {w next : Window} {ticket total : Nat}
    (short : total < 32) (edge : report 32 w ticket = some next)
    (existing : ∀ q, w.covers q → q < total) (inStream : ticket < total) :
    next.ready - w.ready < 32 := by
  have allReady := ready_prefix_packed existing inStream edge
  have length : next.ready ≤ total := by
    by_cases within : next.ready ≤ total
    · exact within
    · have impossible := allReady total (by omega)
      omega
  omega

/-- The seven warps use original token ownership. A skipped route changes the
dense ticket's ordinal but does not move the original token to another warp. -/
def warpWork (senders warp count : Nat) (route : Nat → Bool) : List Nat :=
  (((List.range count).filter route).zipIdx.filter (fun (token, _) => token % senders == warp)).map Prod.snd

theorem out_of_order_keeps_holes :
    ((report 32 ⟨0, 0⟩ 3).bind fun w => report 32 w 1) = some ⟨0, 10⟩ ∧
    ((report 32 ⟨0, 10⟩ 0).bind fun w => report 32 w 2) = some ⟨4, 0⟩ := by
  decide

theorem skipped_route_uses_original_token_owner :
    warpWork 7 0 9 (fun token => token != 0) = [6] ∧
    warpWork 7 1 9 (fun token => token != 0) = [0, 7] := by
  decide

#assert_proof_axioms report_covers_exactly
#assert_proof_axioms report_ends_at_hole
#assert_proof_axioms ready_prefix_packed
#assert_proof_axioms prefix_for_issue
#assert_proof_axioms shift_count_lt_word_of_short_stream
#assert_proof_axioms out_of_order_keeps_holes
#assert_proof_axioms skipped_route_uses_original_token_owner

end DeepEPSenderWindow
