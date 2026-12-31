import AMJoinPairs

/-! A single joined execution as observation target for *every*
original X. Data, conflicts and required paths are invariant. X
itself need not reflect arbitrary physical causes. -/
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

local notation "base" => steps u h.cold p
local notation "fixedX" => exactDevice z p
local notation "goalX" => combined z p fixedX F

structure Observes (z : Supplied u fit h done) (p : Posting v)
    (X : Execution (Event p) Nat) (Y : Execution (Carrier z p) Nat) : Prop where
  reads : ∀ i a, Match z p i a → (_root_.W2.Stream.trace u.bytes h.cold p).access i = .read →
    X.readValue i = Y.readValue a ∧ Match z p (X.readsFrom i) (Y.readsFrom a)
  coherence : ∀ i j a b, Match z p i a → Match z p j b →
    (X.coherence i j ↔ Y.coherence a b)
  conflicts : ∀ i j a b, Match z p i a → Match z p j b →
    conflict (EveningC.SerialCut.program (_root_.W2.Stream.trace u.bytes h.cold p)) i j →
    (X.cause i j ↔ Y.cause a b)
  paths : ∀ i j a b, Match z p i a → Match z p j b → Chain (steps u h.cold p) i j →
    X.cause i j ∧ Y.cause a b

theorem baseRun (fixed0 : OnGraph z) (p : Posting v) :
    Running z p (steps u h.cold p) (exactDevice z p) := (unrestricted fixed0 p).1.running

theorem allData (fixed0 : OnGraph z) (binds : Bound z p F)
    (g : Builds u h.cold p R) (run : Running z p R X) : Observes z p X goalX := by
  have main := baseRun fixed0 p
  have equal {i j : Event p} {a b : Carrier z p} (l : Match z p i a) (r : Match z p j b) :=
    sameCause fixed0 F main (reflectAll fixed0 p) l r
  have ok := run.exactRun.full
  have old := main.exactRun.full
  constructor
  · intro i a hit rd
    obtain ⟨num,src⟩ := reads binds main hit rd
    have x := ok.reads i rd
    have y := old.reads i rd
    exact ⟨x.loaded.trans (y.loaded.symm.trans num),by rw [x.source,← y.source]; exact src⟩
  · intro i j a b left right
    exact (show X.coherence i j ↔ (fixedX).coherence i j by
      rw [ok.coherence,old.coherence]).trans (sameCo F main left right)
  · intro i j a b left right pair
    exact (run.exactRun.directions i j pair).trans
      ((main.exactRun.directions i j pair).symm.trans (equal left right))
  intro i j a b left right path
  refine ⟨?_,(equal left right).mp (path.causal old.valid)⟩
  clear left right
  induction path with
  | edge key => exact (g _ _ key).causal ok.valid
  | join _ _ l r => exact ok.valid.causeTrans l r

theorem actualSame (fixed0 : OnGraph z) (binds : Bound z p F)
    (g : Builds u h.cold p R) (ok : Consistent orig X) :
    Running z p R X ∧ Observes z p X goalX :=
  ⟨running fixed0 g ok,allData fixed0 binds g (running fixed0 g ok)⟩

#assert_proof_axioms baseRun
#assert_proof_axioms allData
#assert_proof_axioms actualSame
#print axioms actualSame
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
