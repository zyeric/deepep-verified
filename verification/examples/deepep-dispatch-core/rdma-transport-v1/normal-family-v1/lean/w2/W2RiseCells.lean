import W2PlusRails

/-! Carry the original C provider forward. No answers are assumed. -/
namespace Q1.Progress.Output.Dispatch.W2.Rise
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open W2PO
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000
variable {g : Graph} {p : Order g} (r : Trim p)
    {P : Program g.E g.A Nat} {B : Launch} {v : Pair.Trace B} {n : Nat}
    {d : D} {m : Direct.Map v d n g.E g.A} {w : EveningC.Gear v d n g.E g.A}

theorem forwardLink {i j} (h : Direct.Link P g.x i j) : Direct.Link P r.x i j := by
  induction h with
  | localOrder po => exact .localOrder po
  | synchronize l rd rf rel acq sc u => exact .synchronize l rd rf rel acq sc u
  | trans _ _ a b => exact .trans a b

theorem clearBuffer (h : EveningC.Buffer P g.x w) :
    EveningC.Buffer P r.x w := by
  refine ⟨h.load,h.store,h.regular,h.fromTile,h.toTile,?_⟩
  intro y f i wr loc
  rcases h.cover y f i wr loc with init|label|co|later
  · exact .inl init
  · exact .inr (.inl label)
  · exact .inr (.inr (.inl co))
  exact .inr (.inr (.inr (.keep later)))

theorem advance (ok : Consistent P r.x)
    (h : EveningC.Capture P g.x m w) : EveningC.Capture P r.x m w where
  cold := h.cold
  ok := ok
  buffer := clearBuffer r h.buffer
  visit := h.visit
  tagged := h.tagged
  waited := h.waited
  write := h.write
  inbound x f := forwardLink r (h.inbound x f)
  arrived x f := forwardLink r (h.arrived x f)
  issued x := forwardLink r (h.issued x)
  reads x f := forwardLink r (h.reads x f)
  returns x f done := forwardLink r (h.returns x f done)
  again x y i j l t own lt f := forwardLink r (h.again x y i j l t own lt f)

theorem forwardVisible {x : Direct.Row v d n} (h : EveningC.Visibility P g.x m w x) :
    EveningC.Visibility P r.x m w x := by
  cases h with
  | full cv done send see =>
    exact .full cv (fun f => forwardLink r (done f)) (forwardLink r send) (forwardLink r see)
  | independent done => exact .independent (fun f => forwardLink r (done f))

theorem forwardPaths (h : EveningC.Handoffs P g.x m w) : EveningC.Handoffs P r.x m w where
  input x i l f := forwardLink r (h.input x i l f)
  reuseInput x y i j l t c s eq lt f := forwardLink r (h.reuseInput x y i j l t c s eq lt f)
  deposit x f := forwardLink r (h.deposit x f)
  ready x i l := forwardVisible r (h.ready x i l)
  beginRead x u := forwardLink r (h.beginRead x u)
  endRead x u := forwardLink r (h.endRead x u)
  reusePeer x y i j l t own eq lt f := forwardLink r (h.reusePeer x y i j l t own eq lt f)
  receiverFill x b := forwardLink r (h.receiverFill x b)
  receiverRead x b := forwardLink r (h.receiverRead x b)
  reuseTile x y own lt b := forwardLink r (h.reuseTile x y own lt b)
  result x f := forwardLink r (h.result x f)
  hidden x b := forwardLink r (h.hidden x b)
  scalar x f u slot := forwardLink r (h.scalar x f u slot)

theorem forwardMemory {cold} (h : Direct.Memory cold P g.x m) : Direct.Memory cold P r.x m :=
  ⟨h.rdma,h.slot,h.tile,h.fetch,h.destination,h.emit,h.regular,h.stores,h.unique,h.writers⟩

theorem forward {a : Direct.Bytes B d} (ok : Consistent P r.x)
    (h : EveningC.Provider v n a P g.x m w) :
    EveningC.Provider v n a P r.x m w :=
  ⟨advance r ok h.flight,forwardMemory r h.memory,forwardPaths r h.links,
    h.effects.pack,h.effects.transmit,h.effects.stage,h.effects.emit⟩


#assert_proof_axioms forwardLink
#assert_proof_axioms forward
#print axioms forward
end Q1.Progress.Output.Dispatch.W2.Rise
