import ECReadback
import ECWindows
import ECFieldsProvider
import ECReference

/-! Reader-facing endpoint for D. To get just the original O1 binding
and the two extra forwarder events, importing ECProvider suffices. -/
namespace EveningC
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (F Use XWord)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat} {a : Bytes B d}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A} {r : R} {e : Item} {i : Clocks}

theorem Provider.atLine (h : Provider v n a P X m w) (l : Line v d r n e i) :
    let x : Row v d n := ⟨r,e,l.observed⟩
    (∀ j, At x j → i = j) ∧
    (∀ u, Passage a P X m w x u) ∧
    (∀ b, Hidden a P X m w x b) ∧
    (∀ f, Read P X (m.read x (.output f)) (m.writer x (.output f)) (a.value x f)) :=
  ⟨fun _ z => l.unique z,h.passage _,h.hidden _,h.answer _⟩

#assert_proof_axioms Provider.atLine
#print axioms Provider.atLine
end EveningC
