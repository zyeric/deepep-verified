import AMInspectEndReaders

/-! The joined address forgets the generation and the reader.
Before reuse, even a skipping reader must inspect. Carry that
dependency to the actual joined cause and writer coherence. -/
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
open EveningC.Reuse.Projection (AtRead)
open EveningC.SerialCut (prior)
variable {x y : Checks p} {d' c' : D} {s' : S} {r' : R} {j' : Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p

theorem checkAddress_iff (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d' c' s' r' j') :
    (G).address (.inr x) = (G).address (.inr y) ↔
      d = d' ∧ c = c' ∧ s = s' ∧ j%4 = j'%4 := by
  have l : Match z p x.val (.inr x) := rfl
  have m : Match z p y.val (.inr y) := rfl
  refine (sameAddress binds run l m).symm.trans ?_
  obtain ⟨i,_,a⟩ := left
  obtain ⟨k,_,b⟩ := right
  rw [a,b]
  change ((Sum.inl (d,Direct.Cell.rdma c s (j%4) .mask) : _root_.W2.Stream.Place) =
    Sum.inl (d',Direct.Cell.rdma c' s' (j'%4) .mask)) ↔ _
  constructor
  · intro eq
    have name : (d,Direct.Cell.rdma c s (j%4) .mask) =
        (d',Direct.Cell.rdma c' s' (j'%4) .mask) := Sum.inl.inj eq
    obtain ⟨dest,rest⟩ := Prod.mk.inj name
    obtain ⟨ch,src,slot,_⟩ := Direct.Cell.rdma.inj rest
    exact ⟨dest,ch,src,slot⟩
  rintro ⟨rfl,rfl,rfl,slot⟩
  rw [slot]

theorem beforeReuse (good : Whole z p rel X F Y)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d c s r' j')
    (slot : j%4 = j'%4) (less : j < j') :
    Y.cause (.inr x) (.inl (F y)) := by
  have l : Match z p x.val (.inr x) := rfl
  have m : Match z p (X.readsFrom y.val) (.inl (F y)) := boundSource binds run y
  apply (good.logical _ _ _ _ l m).mp
  obtain ⟨i,inspect0,a⟩ := left
  obtain ⟨k,inspect1,b⟩ := right
  obtain ⟨_,pack,res,_⟩ := inspect1.reservation h.cold (by decide) (metadataBeforeEnd done inspect1)
  have old : AtRead v d n c s r j .metadata i .mask :=
    ⟨inspect0,metadataBeforeEnd done inspect0,.inr ⟨rfl,rfl⟩⟩
  have early := EveningC.Reuse.Projection.before h.cold old res less slot
  have rd := run.exactRun.full.reads y.val (checkReads u h.cold y)
  have same : (sch).addr x.val = (sch).addr (X.readsFrom y.val) := by
    rw [rd.source,a,b]
    exact congrArg Sum.inl (congrArg (fun w => (d,Direct.Cell.rdma c s w .mask)) slot)
  have before : prior sch x.val (X.readsFrom y.val) := by
    have put : (sch).time (.inl (d,.put c s j' .mask)) = (2*pack,1) :=
      congrArg EveningC.SerialCut.double (_root_.W2.Open.Landing.marked res .mask)
    rw [rd.source,a,b]
    left
    change 2*i < ((sch).time (.inl (d,.put c s j' .mask))).1
    rw [put]
    exact Nat.mul_lt_mul_of_pos_left early (by decide : 0 < 2)
  exact (run.exactRun.directions _ _
    ⟨same,.inr ⟨checkReads u h.cold x,run.exactRun.full.valid.rfIsWrite (checkReads u h.cold y)⟩⟩).mpr before

#assert_proof_axioms checkAddress_iff
#assert_proof_axioms beforeReuse
#print axioms beforeReuse
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
