import AMJoinRead
import AMRenameExact
import AMRenameSeen

/-! Change an original posting record without rebuilding the
joined graph. The right-hand graph may use any fixed q, including
Posting.now. All matching claims use actual event labels. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {q : Posting v} {m r : Event q} {e f : Carrier z q}

theorem decisionMove (a : Shift.Rel p q i m) (b : Shift.Rel p q j r)
    (edge : Decision p n i j) : Decision q n m r := by
  cases edge with
  | copy x f =>
    have l : m = (probe x q).val := a.only rfl
    have w : r = _root_.W2.Stream.load q x.issue f := b.only rfl
    rw [l,w]
    exact .copy x f

theorem guardMove (a : Shift.Rel p q i m) (b : Shift.Rel p q j r)
    (_z : Supplied u fit h done) :
    guarded u h.cold p n i j ↔ guarded u h.cold q n m r :=
  or_congr (a.steps b u h.cold done) ⟨decisionMove a b,decisionMove a.swap b.swap⟩

theorem witnessMove (a : Shift.Rel p q i m) (b : Shift.Rel p q j r)
    (z : Supplied u fit h done) :
    (witness z p).cause i j ↔ (witness z q).cause m r :=
  a.chain b h.cold done (R := closure z p) (T := closure z q)
    (fun _ _ _ _ l w => or_congr (guardMove l w z) (l.sends w z.source))

def Represents (z : Supplied u fit h done) (q : Posting v)
    {p : Posting v} (i : Event p) (e : Carrier z q) :=
  ∃ j, Shift.Rel p q i j ∧ Match z q j e

theorem coverage (fixed0 : OnGraph z) (q : Posting v) (i : Event p) :
    (∃ e, Represents z q i e) ↔ active sch i := by
  constructor
  · rintro ⟨e,m,a,hit⟩
    exact (a.active u h.cold done).mpr ((domain fixed0 _).mp ⟨_,hit⟩)
  intro used
  obtain ⟨m,a⟩ := Shift.total h.cold done q i
  obtain ⟨e,hit⟩ := (domain fixed0 m).mpr ((a.active u h.cold done).mp used)
  exact ⟨e,m,a,hit⟩

theorem sameEvent (fixed0 : OnGraph z) (left : Represents z q i e)
    (right : Represents z q j f) : i = j ↔ e = f := by
  obtain ⟨m,a,l⟩ := left
  obtain ⟨r,b,w⟩ := right
  exact (a.eq_iff b).trans (identity fixed0 l w)

theorem gate (fixed0 : OnGraph z) (hit : Represents z q i e) (k : Nat) :
    Seen z p k i ↔ Live z q k e := by
  obtain ⟨_,a,b⟩ := hit
  exact (a.seen z k).trans (seen_iff fixed0 b)

theorem physicalRep (q : Posting v) (a : Channel.Port v n) (z : Supplied u fit h done) :
    Represents z q (a.rd p) (.inl (a.read z.source)) ∧
    Represents z q (a.wr p) (.inl (a.write z.source)) :=
  ⟨⟨_,Shift.read p q a,Channel.Image.rd a⟩,⟨_,Shift.write p q a,Channel.Image.wr a⟩⟩

theorem inspectionRep (q : Posting v) (x : Checks p) (z : Supplied u fit h done) :
    Represents z q x.val (.inr (Shift.checkMove q x)) :=
  ⟨_,Shift.checkRel q x,rfl⟩

#assert_proof_axioms decisionMove
#assert_proof_axioms guardMove
#assert_proof_axioms witnessMove
#assert_proof_axioms coverage
#assert_proof_axioms sameEvent
#assert_proof_axioms gate
#assert_proof_axioms physicalRep
#assert_proof_axioms inspectionRep
#print axioms inspectionRep
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
