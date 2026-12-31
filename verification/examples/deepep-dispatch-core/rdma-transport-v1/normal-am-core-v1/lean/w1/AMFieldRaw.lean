import AMFieldBuild
import AMFlexible

/-! Replace only the observation times of peer deposits. The original
program, event type, execution, posting predicate and source choices
stay fixed. Ties at the read tick are permitted for these whole cuts. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open CommVerify.DeepEP.Normal (Use F XWord)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue Ended byCut)
open _root_.W2.Mask (Backed)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (tick : Issue v → Nat)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {k : Nat} {e : Ended v} {t : Use} {f : F}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => raw u.bytes cold p tick
local notation "rel" => ordered (program sch) R

theorem moveRoute (ok : Consistent (maskP rel (byCut alt k)) (maskX X (byCut alt k)))
    (orig : Route u p (maskP rel (byCut sch k)) (maskX X (byCut sch k)) e t f) :
    Route u p (maskP rel (byCut alt k)) (maskX X (byCut alt k)) e t f := by
  have land := moveRead ok orig.landing orig.landing.earlier.2.1
  have buf := moveRead ok orig.bufferRead orig.bufferRead.earlier.2.1
  have peer := moveRead ok orig.slotRead orig.slotRead.earlier.2.1
  have tile (w : XWord) (eq : f = .x w) :=
    moveRead ok (orig.tileRead w eq) (orig.tileRead w eq).earlier.2.1
  have snap := moveRead ok orig.snapshot orig.snapshot.earlier.2.1
  exact ⟨orig.operand,land,buf,peer,tile,snap,⟨land.earlier.2.1,buf.earlier.1,orig.copied.2.2⟩,
    ⟨buf.earlier.2.1,peer.earlier.1,orig.posted.2.2⟩,
    fun w eq => ⟨(orig.staged w eq).1,(tile w eq).earlier.1,(orig.staged w eq).2.2⟩,
    fun w eq => ⟨(tile w eq).earlier.2.1,snap.earlier.1,(orig.used w eq).2.2⟩,
    ⟨peer.earlier.2.1,snap.earlier.1,orig.selected.2.2⟩,
    orig.copyValue,orig.sentValue,orig.savedValue,
    ⟨land.earlier.1,snap.earlier.2.1,orig.ordered.2.2⟩⟩

theorem moveResult (ok : Consistent (maskP rel (byCut alt k)) (maskX X (byCut alt k)))
    (orig : Result u p (maskP rel (byCut sch k)) (maskX X (byCut sch k)) e f) :
    Result u p (maskP rel (byCut alt k)) (maskX X (byCut alt k)) e f :=
  ⟨moveRead ok orig.snapshot orig.snapshot.earlier.2.1,
    fun a hit => moveRoute u cold p tick ok (orig.route a hit),orig.computed,orig.locality⟩

def RawResults (S : Event p → Event p → Prop) (Y : Execution (Event p) Nat) :=
  ∀ n, ∀ q : Ended v, q.last < n → ∀ g,
    Result u p (maskP (ordered (program sch) S) (byCut alt n)) (maskX Y (byCut alt n)) q g

structure RawSlice (S : Event p → Event p → Prop) (Y : Execution (Event p) Nat) (n : Nat) :
    Prop where
  backed : Backed (ordered (program sch) S) Y (byCut alt n)
  valid : Consistent (maskP (ordered (program sch) S) (byCut alt n)) (maskX Y (byCut alt n))
  reads : FixedReads (maskP (ordered (program sch) S) (byCut alt n)) alt (maskX Y (byCut alt n))
  data : ∀ q : Ended v, q.last < n → ∀ g,
    Result u p (maskP (ordered (program sch) S) (byCut alt n)) (maskX Y (byCut alt n)) q g
  outputs : Exact (v := v) u n (Cell (maskX Y (byCut alt n)) n)
  nested : ∀ m, n ≤ m →
    maskP (maskP (ordered (program sch) S) (byCut alt m)) (byCut alt n) =
      maskP (ordered (program sch) S) (byCut alt n) ∧
    maskX (maskX Y (byCut alt m)) (byCut alt n) = maskX Y (byCut alt n)

theorem rawSlice_iff (g : Builds u cold p R) (ok : Consistent rel X) (n : Nat) :
    RawSlice u cold p tick R X n ↔ ∀ q : Ended v, q.last < n → tick q.issue < n := by
  obtain ⟨good,out⟩ := fromBuilds u cold p g ok
  have src (r) (rd : (sch).access r = .read) : X.readsFrom r = (sch).fromWrite r :=
    (good.reads r rd).source
  have back := rawBacked u.bytes cold p tick n src
  constructor
  · exact fun s => back.mp s.backed
  intro bound
  have valid := (_root_.W2.Mask.exactRestriction (s := byCut alt n) ok).mpr (back.mpr bound)
  refine ⟨back.mpr bound,valid,maskReads (a := alt) good.reads valid,
    fun q done a => moveResult u cold p tick valid (out n q done a),good.outputs n,?_⟩
  intro m le
  apply _root_.W2.Mask.nested
  intro i live
  exact (inside live.1).mpr (Nat.lt_of_lt_of_le ((inside live.1).mp live) le)

theorem rawAll_iff (g : Builds u cold p R) (ok : Consistent rel X) :
    (∀ n, RawSlice u cold p tick R X n) ↔ ∀ q : Ended v, tick q.issue ≤ q.last := by
  constructor
  · intro all q
    exact Nat.le_of_lt_succ ((rawSlice_iff u cold p tick g ok (q.last+1)).mp
      (all _) q (Nat.lt_succ_self _))
  exact fun bound n => (rawSlice_iff u cold p tick g ok n).mpr
    (fun q early => Nat.lt_of_le_of_lt (bound q) early)

theorem rawResults_iff (g : Builds u cold p R) (ok : Consistent rel X) :
    RawResults u cold p tick R X ↔ ∀ q : Ended v, tick q.issue ≤ q.last := by
  constructor
  · intro all q
    have out := all (q.last+1) q (Nat.lt_succ_self _) (.x 0)
    have route := out.route (.x 0) (.inr ⟨0,rfl,rfl⟩)
    exact Nat.le_of_lt_succ ((rawPosted u.bytes cold p tick (p.done q) (.x 0) (q.last+1)).mp
      route.slotRead.earlier.1)
  exact fun bound n => ((rawAll_iff u cold p tick g ok).mpr bound n).data

#assert_proof_axioms moveRoute
#assert_proof_axioms moveResult
#assert_proof_axioms rawSlice_iff
#assert_proof_axioms rawAll_iff
#assert_proof_axioms rawResults_iff
#print axioms rawResults_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
