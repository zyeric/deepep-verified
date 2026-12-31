import AMFieldBuild
import AMOpenLift

/-! A finite program can generate the selected edges by paths.
For an independent finite execution the paths must remain in its
own program. A full run can instead use its transitive causes and
then restrict to the endpoints. Neither construction changes X. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Consistent Execution Program)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut prefixAt Ended)
set_option maxRecDepth 65536
set_option maxHeartbeats 12500000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A V : Type} {P : Program E A V} {R T : E → E → Prop} {X : Execution E V}

/-- The new program order is already in the given execution. -/
theorem rebase (ok : Consistent (ordered P R) X) (inc : ∀ i j, T i j → X.cause i j) :
    Consistent (ordered P T) X :=
  revise (P := P) (R := R) (S := T) (T := X.cause) ok inc
    (fun r => ok.directSyncCausal (r := r)) ok.causeTrans ok.causeIrrefl (fun _ _ h _ => h)
end

variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {k : Nat}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def BuildsAt (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (k : Nat) (R : Event p → Event p → Prop) :=
  let live := byCut (_root_.W2.Stream.trace u.bytes cold p) k
  ∀ i j, steps u cold p i j → live j → Chain (restricted R live) i j

def Fragment (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (k : Nat) (X : Execution (Event p) Nat) :=
  let s := _root_.W2.Stream.trace u.bytes cold p
  Consistent (maskP (ordered (program s) (steps u cold p)) (byCut s k)) X

theorem ownCut (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (k : Nat) : BuildsAt u cold p k (steps u cold p) :=
  fun i j edge top =>
    .edge ⟨Deps.cutClosed u cold p k i j (inFlow u cold p i j edge) top,top,edge⟩

theorem independent (g : BuildsAt u cold p k R)
    (ok : Consistent (maskP (ordered (program sch) R) (byCut sch k)) X) :
    Fragment u cold k X :=
  rebase (P := prefixAt u.bytes cold p k) (R := restricted R (byCut sch k))
    (T := restricted (steps u cold p) (byCut sch k)) ok
    (fun i j e => (g i j e.2.2 e.2.1).causal (P := prefixAt u.bytes cold p k) ok)

theorem whole (g : Builds u cold p R)
    (ok : Consistent (ordered (program sch) R) X) (k : Nat) :
    Fragment u cold k (maskX X (byCut sch k)) := by
  have sameRun := rebase (T := steps u cold p) ok (fun i j h => (g i j h).causal ok)
  exact (run u cold p sameRun).1.cuts k

theorem Fragment.cover (a : Fragment u cold k X) :
    Covers (prefixAt u.bytes cold p k) X.cause := by
  apply basis_cause ((Clocked.serial sch).mask (byCut sch k))
    ((trace_ranked u.bytes cold p).mask (byCut sch k))
    (R := restricted (steps u cold p) (byCut sch k)) _ a
  intro i j pair
  rw [← basis_cut] at pair
  exact ⟨pair.1,pair.2.1,.inl pair.2.2⟩

/-- Restore the old clock only as an auxiliary source for observations
insensitive to cause. In particular this does not give Slice for X. -/
theorem Fragment.auxiliary (a : Fragment u cold k X) :
    let P := prefixAt u.bytes cold p k
    Cross.Slice u cold k P.programOrder (liftSerial P X) := by
  have serial := restore_cause ((Clocked.serial sch).mask (byCut sch k))
    (R := restricted (steps u cold p) (byCut sch k)) a.cover a
  exact ⟨serial,fun _ _ h => h.1,
    fun _ _ edge live => ⟨depsInside u cold p edge live,live,depTime u cold p edge⟩⟩

theorem Fragment.result (a : Fragment u cold k X) (e : Ended v) (lt : e.last < k) :
    ∀ f, Result u p (maskP (ordered (program sch) (steps u cold p)) (byCut sch k)) X e f :=
  (finite u cold p (k := k) a).2 e lt

#assert_proof_axioms rebase
#assert_proof_axioms ownCut
#assert_proof_axioms independent
#assert_proof_axioms whole
#assert_proof_axioms Fragment.cover
#assert_proof_axioms Fragment.auxiliary
#assert_proof_axioms Fragment.result
#print axioms independent
#print axioms whole
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
