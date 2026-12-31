import DUnified

/-! Extend the joined host-facing mapping to the *whole* public C
interface. All staging and copy events, including actual waits, remain
the supplied events. Only the final emitter and observer are redirected
by Live.mapping. The new local edges are explicit model assumptions. -/
namespace Q1.Progress.Output.Dispatch.Overlay
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {d : D}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}
    (o : Observers z) (pre : Before z m)

variable (actual : ∀ d, EveningC.Provider v n (u.bytes d) g.p g.x (m d) (w d))
    (cut : Cut v n)
    (sep : ∀ d, Live.Unique z d) (apart : ∀ d, Live.Apart z d (m d))

include actual cut sep apart in
theorem all : ∀ k, EveningC.Provider v n (u.bytes k) (schedule pre).program g.x
    (Live.all o m k) (w k) := by
  intro k
  exact provider (m := m k) (d := k) o (schedule pre)
    (fun x b => localEdge pre x (.tile b) (.x b) rfl)
    (fun x f t slot => localEdge pre x (.slot t) f slot) (actual k)
    (Live.binding o (actual k).binding cut (sep k) (apart k))

def bundle (s : Schedule g) (mapping : ∀ k, Direct.Map v k n g.E g.A)
    (gear : ∀ k, EveningC.Gear v k n g.E g.A)
    (fields : ∀ k, EveningC.Provider v n (u.bytes k) s.program g.x (mapping k) (gear k)) :
    Entrance.Source v n u :=
  ⟨s.graph,mapping,gear,fields⟩

def source : Entrance.Source v n u :=
  let fields := all (v := v) (n := n) (u := u) (g := g) (z := z)
    (m := m) (w := w) o pre actual cut sep apart
  bundle (v := v) (n := n) (u := u) (g := g) (schedule pre) (Live.all o m) w fields

#assert_proof_axioms bundle
#assert_proof_axioms all
#assert_proof_axioms source
#print axioms all
end Q1.Progress.Output.Dispatch.Overlay
