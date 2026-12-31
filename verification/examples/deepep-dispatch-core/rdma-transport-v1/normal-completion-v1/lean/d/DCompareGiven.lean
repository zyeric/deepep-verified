import DSupplied
import DStable

/-! Two legitimate observations of the same input and trajectory. The
actual programs and observation events can differ. No state-equivalence
between different histories is used. -/
namespace Q1.Progress.Output.Dispatch.Entrance.Supplied
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d}
    {p : Q1.Progress.Evening.Provider v n} {x : v.Finished n}
    {q : Q1.Progress.Evening.Provider v m} {y : v.Finished m}
    (left : Supplied u fit p x) (right : Supplied u fit q y)

def Agree :=
  let z := left.placed.view (rings u p x fit)
  let l := right.placed.view (rings u q y fit)
  Lookup.answer left.observers = Lookup.answer right.observers ∧
  ∀ d r e, ∀ seen : Actual v d r n e, ∃ also : Actual v d r m e,
    let a : Direct.Row v d n := ⟨r,e,seen⟩
    let b : Direct.Row v d m := ⟨r,e,also⟩
    ∃ i j time birth,
      Through z left.observers (left.source.m d) a i time birth
        (left.source.write d a) (left.source.read d a) ∧
      Through l right.observers (right.source.m d) b j time birth
        (right.source.write d b) (right.source.read d b) ∧
      ((z.plan d).q i.1 r).stop i.2.val = ((l.plan d).q j.1 r).stop j.2.val ∧
      ∀ field, left.source.g.x.readValue (DHost.sample (left.observers.host d) a field) =
        right.source.g.x.readValue (DHost.sample (right.observers.host d) b field)

theorem agree : Agree left right := by
  have h := left.checked.1.through
  have k := right.checked.1.through
  exact ⟨CompletedCuts.answers h k,CompletedCuts.simultaneous h k⟩

#assert_proof_axioms agree
#print axioms agree
end Q1.Progress.Output.Dispatch.Entrance.Supplied
