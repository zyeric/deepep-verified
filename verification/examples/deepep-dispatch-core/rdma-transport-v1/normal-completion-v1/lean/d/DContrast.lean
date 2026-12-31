import DCounter
import DConnection

/-! Weaken a new host observer on the very graph used by the good
observers. All earlier events survive. Both domains retain their exact
device executions. Initial write values are explicit. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 3350000

theorem Original.values {a : Chain.Channel} {h : a.Valid} {c : D}
    {p q : a.Packing} (eq : p = q) (j : a.Joint h c p) :
    (Original.changePack eq j).v = j.v := by
  cases eq
  rfl

theorem Original.initialValue {a : Chain.Channel} {h : a.Valid} {c : D}
    {p q : a.Packing} (eq : p = q) (j : a.Joint h c p) (k : Nat) :
    ((Original.changePack eq j).v 7).initial (.output k (.x 7)) =
      (j.v 7).initial (.output k (.x 7)) := by
  rw [Original.values]

namespace Wrap
open Ordered
variable {n : Nat} {b : Consumer.Both v n input} {run : Original.Programs b}
    {rings : Consumer.Rings b} {usual : Original.Standard b run} {clk : Original.Calls b run}
    {cut : Cut v n} {a : Graph} {m : ∀ d, Direct.Map v d n a.E a.A}
    {fill pull : CellsAt v n a}

theorem contrast (ok : Connected b run rings usual clk cut a m fill pull)
    (zero : ∀ d c k, (((run d).run c).v 7).initial (.output k (.x 7)) = 0) :
    let z := view b run rings usual clk cut a
    let o := host b run rings usual clk cut a
    (∀ d, Probe o d) ∧ (∀ d, Bad cut z d) ∧
      (∀ d c, HEq ((z.runs d).run c) ((run d).run c)) := by
  obtain ⟨_,same,_⟩ := ok.fields.simultaneous
  refine ⟨measured same.result,?_,ok.unchanged⟩
  intro d
  apply hazard
  intro c k
  change ((Original.parts b run d c).v 7).initial (.output k (.x 7)) = 0
  exact (Original.initialValue (Original.packing b d c) ((run d).run c) k).trans (zero d c k)

#assert_proof_axioms Original.values
#assert_proof_axioms Original.initialValue
#assert_proof_axioms contrast
#print axioms contrast
end Wrap
end Q1.Progress.Output.Dispatch
