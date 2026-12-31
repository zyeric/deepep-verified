import DHandoffs

/-! Extend the joined host-facing mapping to the *whole* public C
interface. All staging and copy events, including actual waits, remain
the supplied events. Only the final emitter and observer are redirected
by Live.mapping. The new local edges are explicit model assumptions. -/
namespace Q1.Progress.Output.Dispatch.Overlay
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 850000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} {z : DeviceView v n u g} {d : D}
    {m : Direct.Map v d n g.E g.A} (o : Observers z) (s : Schedule g)
    (hiddenEdge : ∀ x : Direct.Row v d n, ∀ b, Direct.Link s.program g.x
      (m.read x (.tile b)) ((Stack.output z d).writer x (.output (.x b))))
    (scalarEdge : ∀ x : Direct.Row v d n, ∀ f t, EveningC.Fields.slotInput f t →
      Direct.Link s.program g.x (m.read x (.slot t)) ((Stack.output z d).writer x (.output f)))

include hiddenEdge scalarEdge

theorem provider {gear : EveningC.Gear v d n g.E g.A}
    (actual : EveningC.Provider v n (u.bytes d) g.p g.x m gear)
    (cells : Direct.Binding v n (u.bytes d) g.p g.x (Live.mapping o m)) :
    EveningC.Provider v n (u.bytes d) s.program g.x (Live.mapping o m) gear :=
  ⟨s.flight o actual.flight,s.memory cells.cells,
    handoffs o s hiddenEdge scalarEdge actual.links,actual.effects.pack,actual.effects.transmit,actual.effects.stage,
    cells.operations.emit⟩

#assert_proof_axioms provider
#print axioms provider
end Q1.Progress.Output.Dispatch.Overlay
