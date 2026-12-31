import AMChoice
import W2Bank

/-! Delete a single adjacent same-cell conflict. Keep every other
local PO edge and every other same-cell cause, including read/read.
Use the read-choice theorem on this *fixed* pair of orders. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
open CommVerify.EventGraph (Consistent Execution Program)
open EveningC.SerialCut (Schedule program execution prior)
open _root_.W2.Stream (active byCut)
open _root_.W2.Mask (Past)
set_option maxRecDepth 16384
set_option maxHeartbeats 6800000

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {E A : Type}

def Adjacent (s : EveningC.SerialCut.Schedule E A) (a b : E) :=
  ∀ i, s.addr i = s.addr a → prior s a i → ¬ prior s i b

def minusOne (P : Program E A Nat) (a b i j : E) :=
  localOrder P i j ∧ (i = a → j ≠ b)

def without (s : EveningC.SerialCut.Schedule E A) (a b : E) :=
  ordered (program s) (minusOne (program s) a b)

def baseline (s : EveningC.SerialCut.Schedule E A) (a b : E) :=
  recause (execution s) fun i j =>
    (trim (program s) (execution s)).cause i j ∧ (i = a → j ≠ b)

noncomputable def replace (s : EveningC.SerialCut.Schedule E A) (a b r w : E) :=
  choose (without s a b) (baseline s a b) r w

def ValidCut (s : EveningC.SerialCut.Schedule E A) (a b : E) (Y : Execution E Nat) (k : Nat) :=
  Consistent (maskP (without s a b) (byCut s k)) (maskX Y (byCut s k))

structure Changed (s : EveningC.SerialCut.Schedule E A) (a b r old new : E) (Y : Execution E Nat) : Prop where
  original : localOrder (program s) a b
  adjacent : Adjacent s a b
  exactPO : ∀ i j, (without s a b).programOrder i j ↔
    localOrder (program s) i j ∧ (i = a → j ≠ b)
  exactCause : ∀ i j, Y.cause i j ↔
    (trim (program s) (execution s)).cause i j ∧ (i = a → j ≠ b)
  base : Consistent (without s a b) (baseline s a b)
  reference : ∀ k, ValidCut s a b (baseline s a b) k
  good : Consistent (without s a b) Y
  free : Consistent (ordered (program s) (fun _ _ => False)) Y
  orders : FixedOrders (baseline s a b) Y
  others : Others (execution s) Y r
  read : s.access r = .read
  correct : (execution s).readsFrom r = old
  source : Y.readsFrom r = new
  loaded : Y.readValue r = s.value new
  wrong : Y.readsFrom r ≠ (execution s).readsFrom r
  repaired : ∀ Z, Consistent (ordered (program s) (localOrder (program s))) Z →
    Z.readsFrom r = old
  closed : ∀ k, Past (maskX Y (active s)) (byCut s k)
  check : ∀ k, ValidCut s a b Y k ↔ (byCut s k r → byCut s k new)

variable {s : EveningC.SerialCut.Schedule E A} {a b r old new : E}

theorem baseline_ok (span : _root_.W2.Open.Intervals s) (adj : Adjacent s a b) :
    Consistent (without s a b) (baseline s a b) := by
  apply revise (P := program s) (X := execution s) (R := (program s).programOrder)
    (S := minusOne (program s) a b)
    (T := fun i j => (trim (program s) (execution s)).cause i j ∧ (i = a → j ≠ b))
    span.consistent
  · exact fun _ _ e => ⟨⟨e.1.1,e.1.2.1⟩,e.2⟩
  · exact fun _ _ rel => False.elim rel
  · intro i j k l h
    refine ⟨⟨span.consistent.causeTrans l.1.1 h.1.1,l.1.2.trans h.1.2⟩,?_⟩
    intro u v
    subst i k
    exact adj j l.1.2.symm l.1.1 h.1.1
  · exact fun i e => span.consistent.causeIrrefl i e.1.1
  exact fun _ _ e _ => e.1.1

theorem changed (span : _root_.W2.Open.Intervals s) (edge : localOrder (program s) a b)
    (adj : Adjacent s a b) (rd : s.access r = .read)
    (original : s.fromWrite r = old) (ne : new ≠ old)
    (can : Candidate (without s a b) (baseline s a b) r new) :
    Changed s a b r old new (replace s a b r new) := by
  let Y := replace s a b r new
  have ok := baseline_ok span adj
  have valid : Consistent (without s a b) Y := choose_ok ok can
  have free : Consistent (ordered (program s) (fun _ _ => False)) Y :=
    weaken (P := without s a b) (R := fun _ _ => False) (fun _ _ h => False.elim h) valid
  obtain ⟨src,val,same,rest⟩ := chosen (without s a b) (baseline s a b) r new
  have selected : Y.readsFrom r = new := src
  have other : Others (execution s) Y r := rest
  have reference (k) : ValidCut s a b (baseline s a b) k := by
    apply (_root_.W2.Mask.exactRestriction ok).mpr
    exact (_root_.W2.Mask.exactRestriction span.consistent).mp
      (_root_.W2.Stream.restriction span k)
  have past := (_root_.W2.Stream.family span).past
  refine ⟨edge,adj,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,ok,reference,valid,free,same,rest,rd,original,
    src,val,fun eq => ne (src.symm.trans (eq.trans original)),?_,?_,?_⟩
  · intro Z law
    have aux := restore (Clocked.serial s) (local_covers (program s)) law
    exact (span.fixed aux rd).1.trans original
  · intro k i j e
    exact past k i j ⟨e.1,e.2.1,e.2.2.1.1⟩
  intro k
  unfold ValidCut
  rw [_root_.W2.Mask.exactRestriction valid]
  constructor
  · intro kept live
    have back := kept r live rd
    rw [selected] at back
    exact back
  intro one i live read
  by_cases eq : i = r
  · subst i
    rw [selected]
    exact one live
  rw [(other i eq).1]
  exact (_root_.W2.Mask.exactRestriction span.consistent).mp
    (_root_.W2.Stream.restriction span k) i live read

#assert_proof_axioms baseline_ok
#assert_proof_axioms changed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
