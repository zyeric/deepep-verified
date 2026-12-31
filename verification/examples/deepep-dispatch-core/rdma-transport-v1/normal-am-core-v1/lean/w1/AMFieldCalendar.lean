import AMFieldRaw

/-! For the actual execution, past closure checks every extra cause.
For the least execution the lower and inclusive upper deadlines are
already exact. Both use the same original program and execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution Access)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue Ended pull deposit take active byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (tick : Issue v → Nat)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => raw u.bytes cold p tick
local notation "rel" => ordered (program sch) R

theorem deadlines (g : Builds u cold p R) (ok : Consistent rel X) (safe : NoBack alt X) :
    ByRead p tick := by
  constructor
  · intro i sent
    let x : p.Written := ⟨i,sent⟩
    have d : Edge p (pull p i .domain) (deposit p x .domain) := .post x .domain
    obtain ⟨left,right,_⟩ := depActive u cold p (parent p d)
    have early := safe (pull p i .domain) (deposit p x .domain) left right
      ((g _ _ (.inr d)).causal ok)
    change 2*i.start / 2 ≤ 2*tick i / 2 at early
    omega
  intro e
  let i := deposit p (p.done e) (.x 0)
  let j := take p e (.x 0)
  have left : active alt i := by change Access.write ≠ .other; decide
  have right : active alt j := by change Access.read ≠ .other; decide
  have cause : X.cause i j := ((fromBuilds u cold p g ok).1.reads j rfl).earlier
  have early := safe i j left right cause
  change 2*tick e.issue / 2 ≤ 2*e.last / 2 at early
  omega

theorem supplied_iff (g : Builds u cold p R) (ok : Consistent rel X) :
    ((∀ n, RawSlice u cold p tick R X n) ∧ CalendarAt u cold tick R X) ↔ NoBack alt X := by
  have cal : CalendarAt u cold tick R X ↔ Timely alt X ∧ NoBack alt X :=
    calendar ok (s := alt) rfl
  constructor
  · exact fun given => (cal.mp given.2).2
  intro safe
  have h := deadlines u cold p tick g ok safe
  have slices := (rawAll_iff u cold p tick g ok).mpr h.upper
  exact ⟨slices,cal.mpr ⟨(valid_iff ok (s := alt) rfl).mp (fun n => (slices n).valid),safe⟩⟩

theorem least_iff :
    let S := steps u cold p
    let Y := least sch S
    ((∀ n, RawSlice u cold p tick S Y n) ∧ CalendarAt u cold tick S Y) ↔ ByRead p tick := by
  have g := self u cold p
  have ok := (canonical u cold p).1.valid
  refine (supplied_iff u cold p tick g ok).trans ⟨deadlines u cold p tick g ok,?_⟩
  intro h i j _ _ edge
  change Chain (steps u cold p) i j at edge
  exact edge.coarse (s := alt) (fun x y d =>
    coarseLinks u.bytes cold p tick h x y (inLinks u cold p x y d))

theorem arbitraryClock :
    let S := steps u cold p
    let Y := least sch S
    (∃ seen, _root_.W2.Mask.Family (maskP (ordered (program sch) S) (active alt))
      (maskX Y (active alt)) (_root_.W2.Stream.date alt) seen) ↔ ByRead p tick := by
  have g := self u cold p
  have ok := (canonical u cold p).1.valid
  refine (anyCalendar ok (s := alt) rfl).trans ⟨?_,?_⟩
  · exact fun h => deadlines u cold p tick g ok h.2
  intro h
  have family := ((least_iff u cold p tick).mpr h).2
  exact (calendar ok (s := alt) rfl).mp family

#assert_proof_axioms deadlines
#assert_proof_axioms supplied_iff
#assert_proof_axioms least_iff
#assert_proof_axioms arbitraryClock
#print axioms least_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
