import AMSpacing

/-! In the actual protocol one action chooses one channel and one
owner. Equal copy times identify the same issue. Every copy has its
own fixed buffer read even when it was never posted. These two facts
remove the pairwise deposit tests entirely. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Access)
open _root_.W2.Stream (Issue Event Posting Ended active deposit pull)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

/-- Injective even before imposing a cold initial state, fair progress
or any condition on which issues will ultimately be sent. -/
theorem copyStartKey (x y : Issue v) (eq : x.start = y.start) : x = y := by
  change x.item.clock = y.item.clock at eq
  have hx := x.action.event
  have hy := y.action.event
  rw [eq] at hx
  have cx := (Q1.Progress.Native.Joint.eventChosen hx).select
  have cy := (Q1.Progress.Native.Joint.eventChosen hy).select
  have channel : x.item.point.channel = y.item.point.channel := cx.symm.trans cy
  rw [channel] at hx
  let w := v.channel y.item.point.channel
  have pair := Q1.Progress.Native.only
    (o := w.offer y.item.clock) (d := x.d) (d' := y.d) (r := x.r) (r' := y.r)
    (e := .copyToNvl x.item.source x.item.ticket (x.item.point.index%4))
    (f := .copyToNvl y.item.source y.item.ticket (y.item.point.index%4))
    (w.reached y.item.clock) hx hy
  have own : x.owner = y.owner := by
    unfold Issue.owner
    rw [pair.1,channel,pair.2.1]
  have index := x.action.index
  rw [eq,channel,pair.1,pair.2.1] at index
  exact x.key y own (index.symm.trans y.action.index)

theorem pullStill (p : Posting v) (i : Issue v) (f : F) :
    Stationary p (pull p i f) := by
  rintro ⟨x,g,h⟩
  cases h

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat}

local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "firstS" => raw u.bytes cold p Issue.start

theorem pullLive (i : Issue v) (f : F) : active base (pull p i f) := by
  change Access.read ≠ .other
  intro h
  cases h

theorem pullStamp (i : Issue v) (f : F) : stamp firstS (pull p i f) = i.start := by
  change 2*i.start / 2 = i.start
  omega

/-- No stationary active event lies strictly inside an allowed window.
With no completion, this prohibits every later fixed event. -/
def ClearUntil (bound : Ended v → Nat) :=
  ∀ (x : p.Written) (j : Event p), active base j → Stationary p j →
    x.val.start < stamp firstS j → EndsBy p bound x (stamp firstS j)

theorem clearNextCopy (gap : ClearUntil u cold p bound) (x : p.Written) (y : Issue v)
    (lt : x.val.start < y.start) : EndsBy p bound x y.start := by
  have check := gap x (pull p y .domain) (pullLive u cold p y .domain) (pullStill p y .domain)
  rw [pullStamp] at check
  exact check lt

theorem clearApart (gap : ClearUntil u cold p bound) (x y : p.Written) (ne : x ≠ y) :
    Apart p bound x y := by
  rcases Nat.lt_trichotomy x.val.start y.val.start with lt|eq|gt
  · exact .inl (clearNextCopy u cold p gap x y.val lt)
  · exact (ne (Subtype.ext (copyStartKey x.val y.val eq))).elim
  exact .inr (clearNextCopy u cold p gap y x.val gt)

theorem spacingGap_iff :
    Spacing u cold p bound ↔ ClearUntil u cold p bound := by
  constructor
  · intro space x j live still lt
    rcases space.instants x j live still with le|last
    · exact (Nat.not_lt_of_ge le lt).elim
    exact last
  intro gap
  refine ⟨clearApart u cold p gap,?_⟩
  intro x j live still
  by_cases lt : x.val.start < stamp firstS j
  · exact .inr (gap x j live still lt)
  exact .inl (Nat.le_of_not_lt lt)

theorem compatibleGap_iff (limits : ClockLimits p C bound) :
    Compatible u cold p C ↔ ClearUntil u cold p bound :=
  (compatibleSpacing_iff u cold p limits).trans (spacingGap_iff u cold p)

theorem commonGap_iff (limits : ClockLimits p C bound) :
    (∃ R, Works u cold p C R) ↔
      (∀ e : Ended v, bound e ≤ e.last) ∧ ClearUntil u cold p bound := by
  rw [commonSpacing_iff u cold p limits,spacingGap_iff]

theorem byReadGap_iff :
    (∃ R, Works u cold p (ByRead p) R) ↔ ClearUntil u cold p Ended.last :=
  (commonByRead_iff u cold p).trans (spacingGap_iff u cold p)

theorem strictGap_iff :
    (∃ R, Works u cold p (Delay p) R) ↔ ClearUntil u cold p (fun e => e.last-1) :=
  (commonDelay_iff u cold p).trans (spacingGap_iff u cold p)

theorem openLast (gap : ClearUntil u cold p bound) (x : p.Written)
    (none : ∀ e : Ended v, e.issue ≠ x.val) (y : Issue v) : y.start ≤ x.val.start := by
  apply Nat.le_of_not_lt
  intro less
  obtain ⟨e,eq,_⟩ := clearNextCopy u cold p gap x y less
  exact none e eq

theorem openUnique (gap : ClearUntil u cold p bound) (x y : p.Written)
    (noneX : ∀ e : Ended v, e.issue ≠ x.val) (noneY : ∀ e : Ended v, e.issue ≠ y.val) :
    x = y := by
  have same := Nat.le_antisymm (openLast u cold p gap y noneY x.val)
    (openLast u cold p gap x noneX y.val)
  exact Subtype.ext (copyStartKey x.val y.val same)

#assert_proof_axioms copyStartKey
#assert_proof_axioms pullStill
#assert_proof_axioms pullLive
#assert_proof_axioms pullStamp
#assert_proof_axioms clearNextCopy
#assert_proof_axioms clearApart
#assert_proof_axioms spacingGap_iff
#assert_proof_axioms compatibleGap_iff
#assert_proof_axioms commonGap_iff
#assert_proof_axioms byReadGap_iff
#assert_proof_axioms strictGap_iff
#assert_proof_axioms openLast
#assert_proof_axioms openUnique
#print axioms compatibleGap_iff
#print axioms copyStartKey
end Q1.Progress.Output.Dispatch.Late.Night.AM
