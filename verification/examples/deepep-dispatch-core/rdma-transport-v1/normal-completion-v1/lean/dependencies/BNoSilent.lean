import BAtJournal

/-! The archived mask table has no token silent on both destinations.
For these inputs every strict projected control change is visible. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
open Routed (recorded)
variable {B : Launch} {v : Pair.Trace B} {i n : Nat} {c d : D}

def RoutedAll (B : Launch) :=
  ∀ c s t, t < (B.slice c).count s → ∃ d, t ∈ (B.slice c).tokens d s

set_option maxRecDepth 16000 in
theorem allMasks : ∀ (c : D) (s : S) (t : Fin 64),
    (recorded.slice c).flags s 0 t.val ≠ 0 ∨ (recorded.slice c).flags s 1 t.val ≠ 0 := by
  decide +kernel

theorem connected : RoutedAll recorded := by
  intro c s t lt
  have size : (recorded.slice c).count s = 64 := by
    rcases two c with rfl|rfl <;> rcases two s with rfl|rfl <;> decide +kernel
  rcases allMasks c s ⟨t,Nat.lt_of_lt_of_eq lt size⟩ with h|h
  · exact ⟨0,((recorded.slice c).mem _ _ _).mpr ⟨lt,h⟩⟩
  · exact ⟨1,((recorded.slice c).mem _ _ _).mpr ⟨lt,h⟩⟩

theorem noSilent (all : RoutedAll B) (v : Pair.Trace B) (c i) :
    ¬ Lift.LocalJoin (v.channel c) i := by
  intro join
  obtain ⟨s,t,pack,_,miss,_⟩ := join.token
  have waiting := (CreditBridge.packSite (v.channel c) s pack).2.1
  obtain ⟨d,h⟩ := all c s t waiting.1
  exact miss d h

theorem visible (all : RoutedAll B) (h : Advance v c i) : Lift.Visible (v.channel c) i :=
  (Lift.activity h.effective.strict).resolve_right (noSilent all v c i)

theorem event (all : RoutedAll B) (l : Lines v) (h : Advance v c i) :
    ∃ d, ∀ j, i < j → Lift.Recorded (v.channel c) c d i ((l.line c d).point j).frames :=
  (l.changes h).resolve_left (noSilent all v c i)

#assert_proof_axioms allMasks
#assert_proof_axioms connected
#assert_proof_axioms noSilent
#assert_proof_axioms visible
#assert_proof_axioms event
end Q1.Progress.Native.Joint.Mapping
