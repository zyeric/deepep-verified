import AMJoinReuse

/-! An anchor can be any running original, not necessarily the
canonical witness. Only the active part of the partial order must
agree. The criterion tests all active pairs on every cut. -/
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
    {H : Checks q → z.source.g.E} {Y : Execution (Carrier z q) Nat}
    {A : Event q → Event q → Prop} {T : Execution (Event q) Nat}
local notation "later0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "new0" => added z q A H
local notation "shows" => Represents z q

def Aligned (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    {p q : Posting v} (X : Execution (Event p) Nat) (T : Execution (Event q) Nat) :=
  ∀ i j m r, Shift.Rel p q i m → Shift.Rel p q j r →
    active (_root_.W2.Stream.trace u.bytes cold p) i →
    active (_root_.W2.Stream.trace u.bytes cold p) j → (X.cause i j ↔ T.cause m r)

def AllOrder (z : Supplied u fit h done) (q : Posting v) (Y : Execution (Carrier z q) Nat)
    {p : Posting v} (X : Execution (Event p) Nat) :=
  ∀ i j e f, Represents z q i e → Represents z q j f → (X.cause i j ↔ Y.cause e f)

def AllCuts (z : Supplied u fit h done) (q : Posting v) (Y : Execution (Carrier z q) Nat)
    {p : Posting v} (X : Execution (Event p) Nat) :=
  ∀ k i j e f, Represents z q i e → Represents z q j f →
    ((maskX X (Seen z p k)).cause i j ↔ (maskX Y (Live z q k)).cause e f)

theorem anchor_iff (fixed0 : OnGraph z) (joint : Whole z q A T H Y) :
    AllOrder z q Y X ↔ Aligned u h.cold X T := by
  constructor
  · intro all i j m r l w ai aj
    obtain ⟨e,a⟩ := (domain fixed0 m).mpr ((l.active u h.cold done).mp ai)
    obtain ⟨f,b⟩ := (domain fixed0 r).mpr ((w.active u h.cold done).mp aj)
    exact (all i j e f ⟨m,l,a⟩ ⟨r,w,b⟩).trans (joint.logical m r e f a b).symm
  rintro eq i j e f ⟨m,l,a⟩ ⟨r,w,b⟩
  have ai := (l.active u h.cold done).mpr ((domain fixed0 m).mp ⟨e,a⟩)
  have aj := (w.active u h.cold done).mpr ((domain fixed0 r).mp ⟨f,b⟩)
  exact (eq i j m r l w ai aj).trans (joint.logical m r e f a b)

theorem atAll_iff (fixed0 : OnGraph z) : AllCuts z q Y X ↔ AllOrder z q Y X := by
  constructor
  · intro all i j e f l w
    have live := (full_iff fixed0 q n).mpr (Nat.le_refl _)
    have cut := all n i j e f l w
    exact ⟨fun edge => (cut.mp ⟨(gate fixed0 l n).mpr (live e),
      (gate fixed0 w n).mpr (live f),edge⟩).2.2,
      fun edge => (cut.mpr ⟨live e,live f,edge⟩).2.2⟩
  intro same k i j e f l w
  exact and_congr (gate fixed0 l k) (and_congr (gate fixed0 w k) (same _ _ _ _ l w))

theorem moveData (run : Running z p R X) (anchor : Running z q A T)
    (joint : Whole z q A T H Y) (a : shows i e) (rd : (sch).access i = .read) :
    X.readValue i = Y.readValue e ∧ Represents z q (X.readsFrom i) (Y.readsFrom e) := by
  obtain ⟨m,l,hit⟩ := a
  have read : (later0).access m = .read := (l.access u h.cold done).symm.trans rd
  have old := run.exactRun.full.reads i rd
  have new := anchor.exactRun.full.reads m read
  have src := l.source u h.cold done
  obtain ⟨num,b⟩ := joint.data m e hit read
  refine ⟨old.loaded.trans ((src.payload u h.cold done).trans (new.loaded.symm.trans num)),
    _,?_,b⟩
  rw [old.source,new.source]
  exact src

#assert_proof_axioms anchor_iff
#assert_proof_axioms atAll_iff
#assert_proof_axioms moveData
#print axioms moveData
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
