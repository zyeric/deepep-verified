import DOverlay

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

theorem handoffs {gear : EveningC.Gear v d n g.E g.A}
    (h : EveningC.Handoffs g.p g.x m gear) :
    EveningC.Handoffs s.program g.x (Live.mapping o m) gear where
  input x i l f := s.link (h.input x i l f)
  reuseInput x y i j l r c sender same lt f :=
    s.link (h.reuseInput x y i j l r c sender same lt f)
  deposit x f := s.link (h.deposit x f)
  ready x i l := s.visible o (h.ready x i l)
  beginRead x t := s.link (h.beginRead x t)
  endRead x t := s.link (h.endRead x t)
  reusePeer x y i j l r own same lt f :=
    s.link (h.reusePeer x y i j l r own same lt f)
  receiverFill x b := s.link (h.receiverFill x b)
  receiverRead x b := s.link (h.receiverRead x b)
  reuseTile x y own lt b := s.link (h.reuseTile x y own lt b)
  result x f := s.link ((o.ordered d).sync x f)
  hidden x b := hiddenEdge x b
  scalar x f t slot := scalarEdge x f t slot

#assert_proof_axioms handoffs
#print axioms handoffs
end Q1.Progress.Output.Dispatch.Overlay
