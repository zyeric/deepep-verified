import DCellCopy

/-! Preserve the original waiting mode, including independent visibility
when a read-only wait lacks full destination completion. -/
namespace Q1.Progress.Output.Dispatch.Boundary
open CommVerify.EventGraph CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2900000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {g : Graph} (p : Boundary g) (a : Graph)
    {w : EveningC.Gear v d n a.E a.A} {m : Direct.Map v d n a.E a.A}
    {data : Direct.Bytes B d}

theorem visible {x : Direct.Row v d n} (h : EveningC.Visibility a.p a.x m w x) :
    EveningC.Visibility (p.woven a).p (p.woven a).x
      (Union.mapping (Collate.pair g a) true m) (gear a w g) x := by
  cases h with
  | full cv done send observe =>
    exact .full cv (fun f => p.mappedLink a (done f)) (p.mappedLink a send) (p.mappedLink a observe)
  | independent done => exact .independent (fun f => p.mappedLink a (done f))

theorem handoffs (h : EveningC.Handoffs a.p a.x m w) :
    EveningC.Handoffs (p.woven a).p (p.woven a).x
      (Union.mapping (Collate.pair g a) true m) (gear a w g) where
  input x i l f := p.mappedLink a (h.input x i l f)
  reuseInput x y i j l r c s same lt f := p.mappedLink a (h.reuseInput x y i j l r c s same lt f)
  deposit x f := p.mappedLink a (h.deposit x f)
  ready x i l := p.visible a (h.ready x i l)
  beginRead x u := p.mappedLink a (h.beginRead x u)
  endRead x u := p.mappedLink a (h.endRead x u)
  reusePeer x y i j l r own same lt f := p.mappedLink a (h.reusePeer x y i j l r own same lt f)
  receiverFill x b := p.mappedLink a (h.receiverFill x b)
  receiverRead x b := p.mappedLink a (h.receiverRead x b)
  reuseTile x y own lt b := p.mappedLink a (h.reuseTile x y own lt b)
  result x f := p.mappedLink a (h.result x f)
  hidden x b := p.mappedLink a (h.hidden x b)
  scalar x f u slot := p.mappedLink a (h.scalar x f u slot)

theorem provider (h : EveningC.Provider v n data a.p a.x m w) :
    EveningC.Provider v n data (p.woven a).p (p.woven a).x
      (Union.mapping (Collate.pair g a) true m) (gear a w g) :=
  ⟨p.flight a h.flight,(p.cells a h.binding).cells,p.handoffs a h.links,
    h.effects.pack,h.effects.transmit,h.effects.stage,h.effects.emit⟩

#assert_proof_axioms visible
#assert_proof_axioms handoffs
#assert_proof_axioms provider
#print axioms provider
end Q1.Progress.Output.Dispatch.Boundary
