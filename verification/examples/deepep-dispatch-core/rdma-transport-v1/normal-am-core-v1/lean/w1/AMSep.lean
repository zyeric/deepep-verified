import W2Bank
import AMSepOrder
import NWNegative

/-! A pair of *actual* executions on the original carrier. Both pass
every consistency check at every clock cut. The first has a causal family.
For the second even an alternative family matching two timestamps fails. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (Schedule program execution)
open _root_.W2.Stream (date active byCut)
open _root_.W2.Mask (Past Family)
set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

local notation "cutP" => _root_.W2.Mask.program
local notation "cutX" => _root_.W2.Mask.execution

variable {E A : Type}

structure SplitAt (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop)
    (Y Z : Execution E Nat) (i j : E) (a b : Nat) : Prop where
  early : date s i a
  late : date s j b
  time : a < b
  distinct : s.addr i ≠ s.addr j
  original : (program s).programOrder i j
  dropped : ¬ R i j
  smaller : Consistent (ordered (program s) R) Y
  reversed : Consistent (ordered (program s) R) Z
  incomparable : ¬ Y.cause i j ∧ ¬ Y.cause j i
  inverted : Z.cause j i
  strict : ¬ Consistent (program s) Y ∧ ¬ Consistent (program s) Z
  observations : Y.readsFrom = Z.readsFrom ∧ Y.readValue = Z.readValue ∧
    Y.coherence = Z.coherence ∧ ∀ x y, s.addr x = s.addr y →
      (Y.cause x y ↔ (execution s).cause x y) ∧ (Z.cause x y ↔ (execution s).cause x y)
  cuts : ∀ k, Consistent (cutP (ordered (program s) R) (byCut s k)) (cutX Y (byCut s k)) ∧
    Consistent (cutP (ordered (program s) R) (byCut s k)) (cutX Z (byCut s k))
  family : Family (cutP (ordered (program s) R) (active s)) (cutX Y (active s))
    (date s) (byCut s)
  minimal : Critical (cutP (ordered (program s) R) (active s)) (cutX Z (active s))
    (date s) j i b a
  noFamily : ¬ ∃ seen, Family (cutP (ordered (program s) R) (active s))
    (cutX Z (active s)) (date s) seen
  noPast : ∀ k, a < k → k ≤ b → ¬ Past (cutX Z (active s)) (byCut s k)

variable {s : EveningC.SerialCut.Schedule E A} {R : E → E → Prop} {i j : E} {a b : Nat} {side : A → Prop}

theorem stillValid (span : _root_.W2.Open.Intervals s) {X : Execution E Nat}
    (ok : Consistent (ordered (program s) R) X)
    (rf : X.readsFrom = (execution s).readsFrom) (k : Nat) :
    Consistent (cutP (ordered (program s) R) (byCut s k)) (cutX X (byCut s k)) := by
  have src := (_root_.W2.Mask.exactRestriction span.consistent).mp
    (_root_.W2.Stream.restriction span k)
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro r live read
  rw [rf]
  exact src _ live read

theorem separate (span : _root_.W2.Open.Intervals s)
    (sub : ∀ x y, R x y → keepPO (program s) side x y)
    (early : date s i a) (late : date s j b) (lt : a < b)
    (yes : side (s.addr i)) (no : ¬ side (s.addr j)) :
    SplitAt s R (prune (program s) side (execution s))
      (promote (program s) side (execution s)) i j a b := by
  let P := ordered (program s) R
  let Y := prune (program s) side (execution s)
  let Z := promote (program s) side (execution s)
  have small : Consistent P Y := prune_ok span.consistent sub
  have large : Consistent P Z := promote_ok span.consistent sub
  have old : (program s).programOrder i j := by
    have d1 := early.2
    have d2 := late.2
    exact .inl (show (s.time i).1 < (s.time j).1 by omega)
  have lost : ¬ Y.cause i j := fun e => no (e.2 yes)
  have back : ¬ Y.cause j i := fun e => span.consistent.causeIrrefl i
    (span.consistent.causeTrans (span.consistent.programOrderCausal old) e.1)
  have inv : Z.cause j i := .inr ⟨no,yes⟩
  have off : (cutX Z (active s)).cause j i := ⟨late.1,early.1,inv⟩
  have actZ : Consistent (cutP P (active s)) (cutX Z (active s)) := by
    apply (_root_.W2.Mask.exactRestriction large).mpr
    intro r _ read
    change P.access (Z.readsFrom r) ≠ .other
    rw [large.rfIsWrite read]
    decide
  have ref := _root_.W2.Stream.family span
  have checkY (k : Nat) : Consistent (cutP P (byCut s k)) (cutX Y (byCut s k)) :=
    stillValid span small rfl k
  have checkZ (k : Nat) : Consistent (cutP P (byCut s k)) (cutX Z (byCut s k)) :=
    stillValid span large rfl k
  have fam : Family (cutP P (active s)) (cutX Y (active s)) (date s) (byCut s) := by
    refine ⟨ref.exactAt,ref.grows,?_,?_⟩
    · exact fun k x y e => ref.past k x y ⟨e.1,e.2.1,e.2.2.1⟩
    intro k
    have nested := _root_.W2.Mask.nested P Y (s := byCut s k) (t := active s)
      (fun _ h => h.1)
    rw [nested.1,nested.2]
    exact checkY k
  refine ⟨early,late,lt,fun eq => no ((congrArg side eq).mp yes),old,
    fun r => no ((sub _ _ r).2 yes),small,large,⟨lost,back⟩,inv,
    ⟨fun ok => lost (ok.programOrderCausal old),
      fun ok => ok.causeIrrefl i (ok.causeTrans (ok.programOrderCausal old) inv)⟩,
    ⟨rfl,rfl,rfl,fun x y eq => same_cell (program s) side (execution s) (i := x) (j := y) eq⟩,
    fun k => ⟨checkY k,checkZ k⟩,fam,critical (mark := date s) actZ late early lt off,
    _root_.W2.Mask.inversion (mark := date s) actZ late early lt off,?_⟩
  intro k after until0 past
  exact Nat.not_lt_of_ge until0 ((ref.exactAt j b late k).mp
    (past j i off ((ref.exactAt i a early k).mpr after)))

#assert_proof_axioms stillValid
#assert_proof_axioms separate
#print axioms separate
end Q1.Progress.Output.Dispatch.Late.Night.AM
