import CreditSafety

/-! Receipt coordinates are determined before the end of a finite prefix.
Future quantifiers in drop, uniqueness, and monotonicity lemmas express
invariants of all continuations. No completion suffix is needed. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


variable {v' : Run a} {h h' : NativeVote.Index}
  {amount poll write charge claim saved token : Nat} {f1 f2 : Nat → Nat}
  {e : N9.ForwarderBatch.Event}

theorem Same.mark (history : Same u v' n) (lt : i < n) (m : Mark u d s i j) :
    Mark v' d s i j := by
  rw [Mark,←history.state (Nat.le_of_lt lt),←history.state lt]; exact m

theorem Same.event (history : Same u v' n) (lt : i < n) (d : D) (r : R) :
    u.event d r i = v'.event d r i := by
  rw [Run.event,Run.event,history.state (Nat.le_of_lt lt),history.site lt,history.values lt]

theorem Same.access (history : Same u v' n) (lt : i < n) (x : Access u d s r q i e) :
    Access v' d s r q i e := by
  rw [Access,atRow,←history.event lt,←history.state (Nat.le_of_lt lt)]
  exact x

theorem Same.vote (history : Same u v' n) (lt : i < n) (x : RangeVote u d s r i amount) :
    RangeVote v' d s r i amount := by
  simp only [RangeVote,board,raw,report,Run.cut,←history.state (Nat.le_of_lt lt),
    ←history.site lt,←history.values lt]
  exact x

theorem Same.pass (history : Same u v' n) (le : charge ≤ n) (o : Since u d i charge) :
    Since v' d i charge := by
  intro j lo hi site
  have lt := Nat.lt_of_lt_of_le hi le
  rw [board,←history.state (Nat.le_of_lt lt)]
  exact o _ lo hi ((history.site lt).trans site)

theorem Same.request (history : Same u v' n) (lt : i < n) (x : Request u d s w i) :
    Request v' d s w i := by
  simp only [Request,observed,←history.state (Nat.le_of_lt lt),←history.site lt]
  exact x

theorem Same.raised (history : Same u v' n) (lt : i < n) (x : At (issued u d s) i amount) :
    At (issued v' d s) i amount := by
  simp only [At,issued,←history.state (Nat.le_of_lt lt),←history.state lt]
  exact x

namespace NativeVote
theorem Covers.transfer (x : Covers f1 claim poll write saved)
    (eq : ∀ j, j ≤ poll → f1 j = f2 j) (inc : ∀ i j, i ≤ j → f2 i ≤ f2 j) :
    Covers f2 claim poll write saved := by
  exact ⟨x.prior,by rw [←eq write (Nat.le_of_lt x.prior)]; exact x.low,x.high,(eq _ x.prior).symm.trans x.real,inc⟩

theorem Row.transfer (x : Row u d s r charge amount poll write saved)
    (init : u.state 0 = World.initial a) (same : Same u v' n) (le : charge ≤ n) :
    Row v' d s r charge amount poll write saved := by
  have p := Nat.lt_of_lt_of_le x.before le
  have w := Nat.lt_trans x.covers.prior p
  have store : v'.Stores d r s write saved :=
    (same.event w d r).symm.trans x.store.event
  refine ⟨x.before,same.vote p x.vote,same.pass le x.openPass,stored (same.1.symm.trans init) store,?_⟩
  have eq (j : Nat) (hi : j ≤ poll) : report u d s r j = report v' d s r j := by
    rw [report,report,Run.cut,Run.cut,same.state (Nat.le_trans hi (Nat.le_of_lt p))]
  have claim : value u d s r poll = value v' d s r poll := by
    rw [value,value,same.state (Nat.le_of_lt p),same.site p,raw,raw,same.values p,eq _ (Nat.le_refl _)]
  rw [←claim]
  exact x.covers.transfer eq (fun _ _ z => ((v'.grows z).port d r).report s)

#assert_proof_axioms Row.transfer
#assert_proof_axioms Covers.transfer
end NativeVote
end Q1.Progress.CreditBridge.Lift
