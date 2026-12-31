import W2POThin
import W2POProvider

/-! An existing provider over the upper order can be carried to the
minimum order. The only direct non-Link use of cause in Capture is the
unlabelled competing writer at the very same buffer address. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Trim
variable {g : Graph} {p : Order g} (r : Trim p)
    {P : Program g.E g.A Nat} {B : Launch} {v : Pair.Trace B} {n : Nat}
    {d : D} {m : Direct.Map v d n g.E g.A} {w : EveningC.Gear v d n g.E g.A}

theorem link {i j} (h : Direct.Link P p.x i j) : Direct.Link P r.x i j := by
  induction h with
  | localOrder po => exact .localOrder po
  | synchronize l rd rf rel acq sc u => exact .synchronize l rd rf rel acq sc u
  | trans _ _ a b => exact .trans a b

theorem buffer (addr : P.address = g.p.address) (h : EveningC.Buffer P p.x w) :
    EveningC.Buffer P r.x w := by
  refine ⟨h.load,h.store,h.regular,h.fromTile,h.toTile,?_⟩
  intro y f i wr loc
  rcases h.cover y f i wr loc with init|label|co|later
  · exact .inl init
  · exact .inr (.inl label)
  · exact .inr (.inr (.inl co))
  have eq := (h.fromTile y f).trans loc.symm
  rw [addr] at eq
  exact .inr (.inr (.inr (.keep ((p.localCause eq).mp later))))

theorem flight (ok : Consistent P r.x) (addr : P.address = g.p.address)
    (h : EveningC.Capture P p.x m w) : EveningC.Capture P r.x m w where
  cold := h.cold
  ok := ok
  buffer := r.buffer addr h.buffer
  visit := h.visit
  tagged := h.tagged
  waited := h.waited
  write := h.write
  inbound x f := r.link (h.inbound x f)
  arrived x f := r.link (h.arrived x f)
  issued x := r.link (h.issued x)
  reads x f := r.link (h.reads x f)
  returns x f done := r.link (h.returns x f done)
  again x y i j l t own lt f := r.link (h.again x y i j l t own lt f)

theorem visible {x : Direct.Row v d n} (h : EveningC.Visibility P p.x m w x) :
    EveningC.Visibility P r.x m w x := by
  cases h with
  | full cv done send see =>
    exact .full cv (fun f => r.link (done f)) (r.link send) (r.link see)
  | independent done => exact .independent (fun f => r.link (done f))

theorem paths (h : EveningC.Handoffs P p.x m w) : EveningC.Handoffs P r.x m w where
  input x i l f := r.link (h.input x i l f)
  reuseInput x y i j l t c s eq lt f := r.link (h.reuseInput x y i j l t c s eq lt f)
  deposit x f := r.link (h.deposit x f)
  ready x i l := r.visible (h.ready x i l)
  beginRead x u := r.link (h.beginRead x u)
  endRead x u := r.link (h.endRead x u)
  reusePeer x y i j l t own eq lt f := r.link (h.reusePeer x y i j l t own eq lt f)
  receiverFill x b := r.link (h.receiverFill x b)
  receiverRead x b := r.link (h.receiverRead x b)
  reuseTile x y own lt b := r.link (h.reuseTile x y own lt b)
  result x f := r.link (h.result x f)
  hidden x b := r.link (h.hidden x b)
  scalar x f u slot := r.link (h.scalar x f u slot)

theorem memory {cold} (h : Direct.Memory cold P p.x m) : Direct.Memory cold P r.x m :=
  ⟨h.rdma,h.slot,h.tile,h.fetch,h.destination,h.emit,h.regular,h.stores,h.unique,h.writers⟩

theorem provider {a : Direct.Bytes B d} (ok : Consistent P r.x)
    (addr : P.address = g.p.address) (h : EveningC.Provider v n a P p.x m w) :
    EveningC.Provider v n a P r.x m w :=
  ⟨r.flight ok addr h.flight,r.memory h.memory,r.paths h.links,
    h.effects.pack,h.effects.transmit,h.effects.stage,h.effects.emit⟩

#assert_proof_axioms link
#assert_proof_axioms buffer
#assert_proof_axioms flight
#assert_proof_axioms visible
#assert_proof_axioms paths
#assert_proof_axioms memory
#assert_proof_axioms provider
#print axioms provider
end Trim

namespace Thin
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (p : Order g) {z : DeviceView v n u p.graph}
    {m : ∀ d, Direct.Map v d n g.E g.A}
    {w : ∀ d, EveningC.Gear v d n g.E g.A}
    (pre : Overlay.Before z m) (o : Observers z)

theorem host (d : D) :
    DHost.Reader (proposed z m) (bridge p pre).x (Stack.output z d) (o.host d) where
  cell x f := ⟨((o.ordered d).cell x f).read,((o.ordered d).cell x f).address⟩
  sync x f := (bridge p pre).link ((Overlay.schedule pre).link ((o.ordered d).sync x f))

theorem shared
    (old : ∀ d, EveningC.Provider v n (u.bytes d) g.p p.x (m d) (w d))
    (bound : ∀ d, Direct.Binding v n (u.bytes d) g.p p.x (Live.all o m d)) :
    ∀ d, EveningC.Provider v n (u.bytes d) (proposed z m) (bridge p pre).x
      (Live.all o m d) (w d) := by
  have h := (scheduled_iff (g := p.graph) (z := z) o old bound (Overlay.schedule pre)).mpr
    (fun _ x t f used => Overlay.localEdge pre x t f used)
  exact fun d => (bridge p pre).provider (bridge p pre).stamp.consistent rfl (h d)

#assert_proof_axioms host
#assert_proof_axioms shared
#print axioms host
#print axioms shared
end Thin
end Q1.Progress.Output.Dispatch.W2PO
