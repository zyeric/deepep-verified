import AMGateProof
import AMGateOrder

/-! Clock families need not be compatible with one another for
existence of a single agreeing execution. The exact test is on the
same target, with no unknown logical execution in its hypotheses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Posting Issue Ended)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 24500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {p : Posting v}
    {t : Issue v → Nat} {C : (Issue v → Nat) → Prop}
local notation "model0" => W2.Rise.model u fit h done

theorem gateExact (main : Endpoint model0) :
    CompleteAgreement model0 p C ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t := by
  refine ⟨?_,allGates main⟩
  intro q t mt
  have legal := ((fullDevice_iff (onGraph main)).mp q).1 t mt
  exact ⟨legal,(gateTest_iff legal).mp (gateOrderNeeded main q mt)⟩

theorem allDelay_iff (main : Endpoint model0) (p : Posting v) :
    CompleteAgreement model0 p (Delay p) ↔ Subsingleton (Issue v) := by
  refine ⟨?_,fun one => allGates main (fun t legal => ⟨legal.byRead,singletonClock one⟩)⟩
  intro ok
  have none (x y : Ended v) (lt : x.issue.start < y.issue.start) : False := by
    have pair := (depositSends_iff u fit h done p x y .domain .domain).mpr lt
    have match0 := (depositDelay_iff u h.cold p x y .domain .domain).mp
      (forcedStamp (onGraph main) ok pair)
    rcases match0 with rfl|cut
    · exact Nat.lt_irrefl _ lt
    have eq := oneFinish main ok ⟨_,startDelay p⟩ x y
    have more := (plusDelay p).prior y
    change y.issue.start + 1 < y.last at more
    omega
  constructor
  intro a b
  obtain ⟨x,hx⟩ := visit h.cold done a
  obtain ⟨y,hy⟩ := visit h.cold done b
  have same : x.issue.start = y.issue.start :=
    Nat.le_antisymm (Nat.le_of_not_lt (none y.endAt x.endAt))
      (Nat.le_of_not_lt (none x.endAt y.endAt))
  exact hx.symm.trans ((copyStartKey x.issue y.issue same).trans hy)

theorem initialOfPlus (law : GateTest v n startPlusOne) : GateTest v n Issue.start := by
  refine ⟨law.finish,law.landLand,?_,?_⟩
  · intro d d' a b lt
    exact Nat.le_of_lt (law.putLand a b lt)
  intro d d' a b lt
  exact Nat.le_of_lt (law.putCopy a b lt)

theorem maxAgreement (main : Endpoint model0) (p : Posting v) :
    CompleteAgreement model0 p (MaxWindow u h.cold p) ↔ GateTest v n startPlusOne := by
  refine ⟨fun ok => ((gateExact main).mp ok _ (plusStrict u h.cold p).1).2,?_⟩
  intro test
  apply (fullDevice_iff (onGraph main)).mpr
  refine ⟨fun _ hit => maxRead u h.cold p hit,?_⟩
  intro i j e f a b edge
  have live := (((onGraph main).images p).domain j).mp ⟨f,b⟩
  have lo := (startDelay p).byRead
  have hi := (plusDelay p).byRead
  exact (maxRobustTwo_iff u h.cold p i j live.1).mpr
    ⟨gateBound main lo ((gateTest_iff lo).mpr (initialOfPlus test)) a b edge,
      gateBound main hi ((gateTest_iff hi).mpr test) a b edge⟩

theorem strictAgreement (main : Endpoint model0) (p : Posting v) :
    CompleteAgreement model0 p (MaxStrict u h.cold p) ↔ GateTest v n startPlusOne := by
  refine ⟨fun ok => ((gateExact main).mp ok _ (plusStrict u h.cold p)).2,?_⟩
  intro test
  have all := (gateExact main).mp ((maxAgreement main p).mpr test)
  exact (gateExact main).mpr (fun t hit => all t hit.1)

#assert_proof_axioms gateExact
#assert_proof_axioms allDelay_iff
#assert_proof_axioms maxAgreement
#assert_proof_axioms strictAgreement
#print axioms gateExact
#print axioms allDelay_iff
#print axioms maxAgreement
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
