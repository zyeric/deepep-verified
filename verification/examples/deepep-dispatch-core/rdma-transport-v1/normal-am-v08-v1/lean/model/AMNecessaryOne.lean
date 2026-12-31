import AMExactClient
import AMDepositOrder
import AMSingleIssue

/-! All mapped device causes and all admissible clocks are incompatible
as soon as there are two different issues. Distinct retirements use
the cross-output fence, equal retirements use independently delayed
peer stores. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue Ended emit fetch deposit)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 24500000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {C : (Issue v → Nat) → Prop}
local notation "model0" => W2.Rise.model u fit h done

def CompleteAgreement (z : Supplied u fit h done) (p : Posting v) (C : (Issue v → Nat) → Prop) :=
  ∃ X, Joint z p C X ∧ Realizes z p z.source.g.x.cause X

theorem forcedStamp (fixed0 : OnGraph z) (ok : CompleteAgreement z p C)
    {i j : Event p} (hit : Sends p z.source i j) :
    RobustFor u h.cold p C i j := by
  obtain ⟨e,f,a,b,edge⟩ := hit
  exact ((fullDevice_iff fixed0).mp ok).2 _ _ _ _ a b edge

theorem oneFinish (main : Endpoint model0) (ok : CompleteAgreement model0 p C)
    (ne : ∃ t, C t) (x y : Ended v) : x.last = y.last := by
  have both (a b : Ended v) : a.last ≤ b.last :=
    (outputRobust_iff u h.cold p a b .domain .domain C).mp
      (forcedStamp (onGraph main) ok (outputSends u fit h done p a b .domain .domain)) ne
  exact Nat.le_antisymm (both x y) (both y x)

theorem oneRequired (main : Endpoint model0) (ok : CompleteAgreement model0 p (ByRead p)) :
    Subsingleton (Issue v) := by
  have none (x y : Ended v) (lt : x.issue.start < y.issue.start) : False := by
    have pair := (depositSends_iff u fit h done p x y .domain .domain).mpr lt
    have match0 := (depositRead_iff u h.cold p x y .domain .domain).mp
      (forcedStamp (onGraph main) ok pair)
    rcases match0 with rfl|cut
    · exact Nat.lt_irrefl _ lt
    have eq := oneFinish main ok ⟨_,(startDelay p).byRead⟩ x y
    exact Nat.not_le_of_lt y.after (eq ▸ cut)
  constructor
  intro a b
  obtain ⟨x,hx⟩ := visit h.cold done a
  obtain ⟨y,hy⟩ := visit h.cold done b
  have same : x.issue.start = y.issue.start :=
    Nat.le_antisymm (Nat.le_of_not_lt (none y.endAt x.endAt))
      (Nat.le_of_not_lt (none x.endAt y.endAt))
  exact hx.symm.trans ((copyStartKey x.issue y.issue same).trans hy)

#assert_proof_axioms forcedStamp
#assert_proof_axioms oneFinish
#assert_proof_axioms oneRequired
#print axioms oneRequired
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
