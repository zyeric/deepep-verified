import AHCoordinate

/-! Private column steps compose in sender, wire, scanner order. The
world supplies each operand at its own attempt index. Intermediate
F2 states are private microsteps and cannot borrow a later B sample. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat} {z : F}
  {w : Wire} {g : Spec 8} {b : Scanner} {p : Ports} {o : ScanRead}

structure Supply (s : S) (b : Scanner) (p : Ports) (o : ScanRead) (z : F) : Prop where
  paid : ∀ r, z.book.cell.reported r = (p r).report s
  retired : ∀ r, z.book.cell.retired r = (p r).retired
  time : z.book.clock ≤ z.now
  limit : b.cursor ≤ 8
  possible : PossibleFlags b
  finish : b.exited = false → b.cursor = 8 → b.sample (activeLane s) = none → b.empty = true
  source : ∀ r : R, b.exited = false → b.cursor = r.val → ∀ f, b.flags = some f →
    f (activeLane s) = false → min (o.head (activeLane s) r) ((p r).report s) ∈ z.book.seen r

theorem scan (chunk : g.chunk = 2) (h : Fits s b z w) (supply : Supply s b p o z) :
    ChangeScan g z s b (b.tick p o) w (scanTags s b p o) := by
  cases on : b.exited with
  | true =>
    simp only [Scanner.tick,scanTags,on,↓reduceIte]
    exact ChangeScan.idle g h rfl h.1
  | false =>
    by_cases small : b.cursor < 8
    · let r : R := ⟨b.cursor,small⟩
      cases held : b.flags with
      | none =>
        simp only [Scanner.tick,scanTags,on,Bool.false_eq_true,↓reduceIte,small,held]
        exact readFlag g h on rfl held (supply.retired r) o
      | some f =>
        simp only [Scanner.tick,scanTags,on,Bool.false_eq_true,↓reduceIte,small,held]
        cases yes : f (activeLane s) with
        | true => exact skip g h held yes p o r
        | false => exact readHead g h on rfl held yes (supply.paid r) (supply.source r on rfl f held yes)
    · have atEnd : b.cursor = 8 := Nat.le_antisymm supply.limit (Nat.le_of_not_gt small)
      have clear : b.flags = none := by
        cases flag : b.flags with
        | none => rfl
        | some f => exact False.elim (small (supply.possible f flag))
      simp only [Scanner.tick,scanTags,on,Bool.false_eq_true,↓reduceIte,small,dite_false]
      exact closeScan chunk h on atEnd clear (supply.finish on atEnd) supply.time

theorem supply (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (h : Fields d s (afterWire u i) z) (past : Past u d s i z)
    (path : ForwardCredit.Reached (spec a c d s) z) (site : u.site i = .scan d) :
    Supply s (board u d i) ((u.state i).ports d) (scanRead (u.values i) d) z := by
  have inv := ForwardCredit.invariant (valid a c d s) path
  refine ⟨h.reported inv,h.retired inv,(nowSeen path).1,
    (((u.sound i).scan d).columns s).cursorBound,possible u d init i,
    fun on full => ok.exit site on full s,?_⟩
  intro r live atR f flags no
  have asked : (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) := by
    unfold board at live atR flags
    simp [World.asks,site,live,atR,flags,no]
  obtain ⟨j,le,eq⟩ := ok.scan s r asked
  have mem := past.reports j le r
  rw [eq] at mem
  simp only [scanRead,lane_source_active]
  exact mem

def beforeOwners (u : Run a) (i : Nat) : World :=
  {u.state (i+1) with endp := (u.state i).endp}

theorem scanMove (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (h : Fields d s (afterWire u i) z) (past : Past u d s i z)
    (path : ForwardCredit.Reached (spec a c d s) z) :
    ∃ y, Local (spec a c d s) z y
      (if u.site i = .scan d then scanTags s (board u d i) ((u.state i).ports d)
        (scanRead (u.values i) d) else []) ∧ Fields d s (beforeOwners u i) y := by
  have change : ChangeScan (spec a c d s) z s (board u d i) (board u d (i+1))
      (network u i d s)
      (if u.site i = .scan d then scanTags s (board u d i) ((u.state i).ports d)
        (scanRead (u.values i) d) else []) := by
    have fits : Fits s (board u d i) z (network u i d s) := ⟨h.scanner,h.queue⟩
    by_cases site : u.site i = .scan d
    · rw [ite_eq_left site,show board u d (i+1) = _ from Extra.scanStep d i site]
      exact scan rfl fits (supply init ok h past path site)
    rw [ite_eq_right site,show board u d (i+1) = _ from Extra.scanFrame d i site]
    exact ChangeScan.idle _ fits rfl fits.1
  have wire : (u.state (i+1)).wire d s =
      (network u i d s).credit ((board u d i).issued s) ((board u d (i+1)).issued s) := by
    unfold board
    rw [u.next]
    rfl
  obtain ⟨book,k,steps,matched,account⟩ := change
  refine ⟨_,steps,⟨h.lane,h.bits,?_,?_,?_,h.cache,matched,?_⟩⟩
  · change z.ready = ((u.state (i+1)).wire d s).sent
    rw [wire,Wire.sent_credit]; exact h.sent
  · change z.published = ((u.state (i+1)).wire d s).published
    rw [wire,Wire.pub_credit]; exact h.published
  · change z.applied = ((u.state (i+1)).wire d s).applied
    rw [wire,Wire.applied_credit]; exact h.applied
  · change Dues book.issues ((u.state (i+1)).wire d s).applied
      ((u.state (i+1)).wire d s).grants ((board u d (i+1)).issued s)
    rw [wire,Wire.applied_credit]; exact account

theorem privateMove (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (h : Fields d s (u.state i) z) (past : Past u d s i z)
    (path : ForwardCredit.Reached (spec a c d s) z) :
    ∃ y, Local (spec a c d s) z y (controls u d s i) ∧ Fields d s (beforeOwners u i) y := by
  obtain ⟨r,send,mid⟩ := transmit init h past ok c
  obtain ⟨m,move,net⟩ := wireMove mid c
  have x := send.join move
  obtain ⟨y,vote,last⟩ := scanMove init ok net (past.later x.keep) (x.reached path)
  exact ⟨y,x.join vote,last⟩

#assert_proof_axioms scan
#assert_proof_axioms privateMove
end Q1.Progress.CreditBridge.Lift
