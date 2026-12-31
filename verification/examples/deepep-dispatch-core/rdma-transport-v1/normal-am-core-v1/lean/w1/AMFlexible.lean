import AMWindow
import AMAligned

/-! Whole-tick cuts of one execution. At a tie we never appeal to
the lexicographic serial execution for the proposed calendar.
The old micro-order is used only to identify a local conflict basis.
Cuts that contain the target of a read keep its actual source. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F Use XWord)
open _root_.W2.Stream (Posting Issue Ended Event Place active byCut date)
open _root_.W2.Mask (Family Backed)
open EveningC.SerialCut (program)
open EveningC (Read)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section Mask
variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {s t : E → Prop} {i j : E} {n : Nat}

theorem moveRead (ok : Consistent (maskP P t) (maskX X t))
    (old : Read (maskP P s) (maskX X s) i j n) (on : t i) :
    Read (maskP P t) (maskX X t) i j n := by
  have read : (maskP P t).access i = .read :=
    _root_.W2.Mask.rd.mpr ⟨on,(_root_.W2.Mask.rd.mp old.read).2⟩
  have write := ok.rfIsWrite read
  have src : (maskX X t).readsFrom i = j := old.source
  rw [src] at write
  exact EveningC.readOf ok read ⟨(_root_.W2.Mask.wr.mp write).1,on,old.earlier.2.2⟩
    src old.loaded

theorem maskReads {a : EveningC.SerialCut.Schedule E A}
    (facts : FixedReads P a X) (ok : Consistent (maskP P t) (maskX X t)) :
    FixedReads (maskP P t) a (maskX X t) := by
  intro r rd
  obtain ⟨live,read⟩ := _root_.W2.Mask.rd.mp rd
  have w := facts r read
  have src : (maskX X t).readsFrom r = a.fromWrite r := w.source
  have write := ok.rfIsWrite rd
  rw [src] at write
  exact EveningC.readOf ok rd ⟨(_root_.W2.Mask.wr.mp write).1,live,w.earlier⟩ src w.loaded
end Mask

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) {p : Posting v} (tick : Issue v → Nat)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}

local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => raw u.bytes cold p tick
local notation "rel" => ordered (program base) R

theorem movePath {k : Nat} {e : Ended v} {t : Use} {w : XWord} {f : F}
    (ok : Consistent (maskP rel (byCut alt k)) (maskX X (byCut alt k)))
    (old : Path u p (maskP rel (byCut base k)) (maskX X (byCut base k)) e t w f) :
    Path u p (maskP rel (byCut alt k)) (maskX X (byCut alt k)) e t w f := by
  have land := moveRead ok old.landing old.landing.earlier.2.1
  have middle := moveRead ok old.bufferRead old.bufferRead.earlier.2.1
  have peer := moveRead ok old.slotRead old.slotRead.earlier.2.1
  have tile := moveRead ok old.tileRead old.tileRead.earlier.2.1
  have snap := moveRead ok old.snapshot old.snapshot.earlier.2.1
  exact ⟨land,middle,peer,tile,snap,⟨land.earlier.2.1,middle.earlier.1,old.copied.2.2⟩,
    ⟨middle.earlier.2.1,peer.earlier.1,old.posted.2.2⟩,
    ⟨old.staged.1,tile.earlier.1,old.staged.2.2⟩,
    ⟨tile.earlier.2.1,snap.earlier.1,old.used.2.2⟩,
    ⟨peer.earlier.2.1,snap.earlier.1,old.arg.2.2⟩,
    old.copyValue,old.sentValue,old.savedValue,old.computed,
    ⟨land.earlier.1,snap.earlier.2.1,old.ordered.2.2⟩⟩

structure Slice (S : Event p → Event p → Prop) (X : Execution (Event p) Nat) (k : Nat) :
    Prop where
  backed : Backed (ordered (program base) S) X (byCut alt k)
  valid : Consistent (maskP (ordered (program base) S) (byCut alt k)) (maskX X (byCut alt k))
  reads : FixedReads (maskP (ordered (program base) S) (byCut alt k)) alt (maskX X (byCut alt k))
  data : ∀ e : Ended v, e.last < k → ∀ t w f,
    Path u p (maskP (ordered (program base) S) (byCut alt k)) (maskX X (byCut alt k)) e t w f
  outputs : Exact (v := v) u k (Cell (maskX X (byCut alt k)) k)
  nested : ∀ n, k ≤ n →
    maskP (maskP (ordered (program base) S) (byCut alt n)) (byCut alt k) = maskP (ordered (program base) S) (byCut alt k) ∧
    maskX (maskX X (byCut alt n)) (byCut alt k) = maskX X (byCut alt k)

theorem slices_iff (g : Generates u cold p R) (ok : Consistent rel X) :
    (∀ k, Slice u cold tick R X k) ↔ ∀ e : Ended v, tick e.issue ≤ e.last := by
  have iff := window_cuts_iff u cold p tick g ok
  refine ⟨fun all => iff.mp fun k => (all k).valid,?_⟩
  intro bound k
  obtain ⟨run,path⟩ := paths u cold g ok
  have sat := iff.mpr bound k
  refine ⟨(_root_.W2.Mask.exactRestriction ok).mp sat,sat,
    maskReads (a := alt) run.reads sat,fun e lt t w f =>
      movePath u cold tick sat (path k e lt t w f),run.outputs k,?_⟩
  intro n le
  apply _root_.W2.Mask.nested
  intro i on
  exact (inside on.1).mpr (Nat.lt_of_lt_of_le ((inside on.1).mp on) le)

def CalendarAt (S : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  Family (maskP (ordered (program base) S) (active alt)) (maskX X (active alt)) (date alt) (byCut alt)

theorem supplied_iff (g : Generates u cold p R) (ok : Consistent rel X) :
    ((∀ k, Slice u cold tick R X k) ∧ CalendarAt u cold tick R X) ↔ NoBack alt X := by
  have iff := window_given u cold p tick g ok
  refine ⟨fun h => iff.mp h.2,fun safe => ⟨?_,iff.mpr safe⟩⟩
  exact (slices_iff u cold tick g ok).mpr (window_needs u cold p tick g ok safe).upper

/-- This is the identical least execution for *all* proposed timestamps. -/
theorem leastSlices (p : Posting v) :
    let S := links u cold p
    let Y := least (_root_.W2.Stream.trace u.bytes cold p) S
    ∀ clock : Issue v → Nat,
      (((∀ k, Slice u cold clock S Y k) ∧ CalendarAt u cold clock S Y) ↔ ByRead p clock) := by
  intro S Y clock
  have g := linksGenerate u cold p
  have ok := (leastRun u cold g (linksSub u cold p)).1.valid
  exact ⟨fun h => (window_iff u cold p clock).mp h.2,fun h =>
    ⟨(slices_iff u cold clock g ok).mpr h.upper,(window_iff u cold p clock).mpr h⟩⟩

#assert_proof_axioms moveRead
#assert_proof_axioms maskReads
#assert_proof_axioms movePath
#assert_proof_axioms slices_iff
#assert_proof_axioms supplied_iff
#assert_proof_axioms leastSlices
#print axioms leastSlices
end Q1.Progress.Output.Dispatch.Late.Night.AM
