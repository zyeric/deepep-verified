import AMSuffixExit

/-! Exact, local criterion for one given original execution. Both
projections and the boundary test use the original X.cause. The
quantifier over calendars is optional, and includes masked runs. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue byCut)
open Cross (Match SamePrefix)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event q} {a b : Event p}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
    {C : (Issue w → Nat) → Prop}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "base" => steps u h.cold q
local notation "prog" => ordered (program new) base
local notation "rel" => edges u cold h.cold n q X
local notation "small" => minimal u cold h.cold n q X
local notation "maskX" => _root_.W2.Mask.execution

variable {e f : z.source.g.E} {k : Event q}
local notation "img" => Channel.Image q z.source
local notation "sent" => Channel.Contains q z.source rel z.source.g.x.cause

theorem local_iff (given : GraphLift z n cold X Y) :
    sent ↔ ProjectsAll z n cold q X ∧ NextWrite z n cold q X := by
  refine ⟨components,?_⟩
  rintro ⟨direct,next⟩ i j e f l r path
  have fixed0 := given.fixed
  rcases (shape_iff given.original.original given.original.run.valid).mp path with
    straight|hit|⟨d,hit,tail⟩
  · exact Channel.chainDevice done (fixed0.images q) fixed0.apart l r straight
  · exact sendRecorded direct l r hit
  by_cases seen : Channel.Inspects d
  · rcases tail.head with step|⟨t,step,after⟩
    · exact sendFirst given direct next l r hit seen step
    obtain ⟨g,y⟩ := (afterCheck fixed0 seen step).2.2
    exact z.source.g.ok.causeTrans (sendFirst given direct next l y hit seen step)
      (Channel.chainDevice done (fixed0.images q) fixed0.apart y r after)
  obtain ⟨g,y⟩ := ((fixed0.images q).domain d).mpr ⟨hit.bounds.2.1,seen⟩
  exact z.source.g.ok.causeTrans (sendRecorded direct l y hit)
    (Channel.chainDevice done (fixed0.images q) fixed0.apart y r tail)

theorem agrees_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, GraphLift z n cold X Z ∧ Channel.Agrees z q Z) ↔
      ProjectsAll z n cold q X ∧ NextWrite z n cold q X :=
  (unclocked_iff given).trans (local_iff given)

theorem test_iff (given : GraphLift z n cold X Y) :
    Test z n cold q X C ↔ ProjectsAll z n cold q X ∧ NextWrite z n cold q X ∧
      (∀ t, C t → ByRead q t) ∧ SafeTimes u cold h.cold n q X C := by
  constructor
  · intro test
    obtain ⟨direct,next⟩ := (local_iff given).mp test.sends
    exact ⟨direct,next,test.deadlines,test.times⟩
  rintro ⟨direct,next,bound,times⟩
  exact ⟨bound,times,(local_iff given).mpr ⟨direct,next⟩⟩

theorem criterion (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, GraphLift z n cold X Z ∧ Channel.Joint z q C Z) ↔
      ProjectsAll z n cold q X ∧ NextWrite z n cold q X ∧
        (∀ t, C t → ByRead q t) ∧ SafeTimes u cold h.cold n q X C :=
  (joint_iff given).trans (test_iff given)

theorem observed_iff (given : GraphLift z n cold X Y) :
    (∃ Z : Execution (Event q) Nat, SamePrefix u cold h.cold n X Z ∧ Channel.Joint z q C Z) ↔
      ProjectsAll z n cold q X ∧ NextWrite z n cold q X ∧
        (∀ t, C t → ByRead q t) ∧ SafeTimes u cold h.cold n q X C :=
  (same_iff given).trans (test_iff given)

#assert_proof_axioms local_iff
#assert_proof_axioms agrees_iff
#assert_proof_axioms test_iff
#assert_proof_axioms criterion
#assert_proof_axioms observed_iff
#print axioms criterion
#print axioms agrees_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
