import AMInspectEndSlot

/-! On the same landing cell the direction of both the inspection
hazard and the coherence edge is exactly absolute ticket order. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open EveningC (Read)
open Native.Joint (Token Readout)
variable {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
local notation "G" => added z p rel F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
variable {x y : Checks p} {r' : R} {j' : Nat}

theorem orderedMasks (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d c s r' j')
    (slot : j%4 = j'%4) (edge : Y.cause (.inr x) (.inl (F y))) :
    Y.coherence (.inl (F x)) (.inl (F y)) := by
  have first := checkRead good fixed0 binds run x
  have last := checkRead good fixed0 binds run y
  have addr := (checkAddress_iff binds run left right).mpr ⟨rfl,rfl,rfl,slot⟩
  exact good.valid.causalWritesCoherent first.write last.write addr
    (good.valid.causeTrans first.earlier edge)

theorem maskCo_iff (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d c s r' j')
    (slot : j%4 = j'%4) :
    Y.coherence (.inl (F x)) (.inl (F y)) ↔ j < j' := by
  constructor
  · intro co
    rcases Nat.lt_trichotomy j j' with less|eq|greater
    · exact less
    · have same := (checkWriter_iff fixed0 binds left right).mpr ⟨rfl,rfl,rfl,eq⟩
      rw [same] at co
      exact (good.valid.coherenceIrrefl _ co).elim
    have rev := orderedMasks good fixed0 binds run right left slot.symm
      (beforeReuse good binds run right left slot.symm greater)
    exact (good.valid.coherenceIrrefl _ (good.valid.coherenceTrans co rev)).elim
  exact fun lt => orderedMasks good fixed0 binds run left right slot
    (beforeReuse good binds run left right slot lt)

theorem beforeReuse_iff (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d c s r' j')
    (slot : j%4 = j'%4) :
    Y.cause (.inr x) (.inl (F y)) ↔ j < j' :=
  ⟨fun edge => (maskCo_iff good fixed0 binds run left right slot).mp
    (orderedMasks good fixed0 binds run left right slot edge),
    beforeReuse good binds run left right slot⟩

#assert_proof_axioms orderedMasks
#assert_proof_axioms maskCo_iff
#assert_proof_axioms beforeReuse_iff
#print axioms maskCo_iff
#print axioms beforeReuse_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
