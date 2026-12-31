import NTWire
import EVIngressDirect

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 240000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "ch0" => channels u h done fit
local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "num0" => mixedSerial u fit h done p
local notation "q0" => mixedQuiet u fit h done p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

/-- The universal body of Direct.Missing, generalized over the
    endpoint selector. A reference may restore every omitted PO edge
    and still have no cause, PO, synchronization or generated path into
    an active native take. Every synchronized cut does add that cause. -/
theorem originalGap {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    {k : Nat} {r : E0} (qr : q0 r) (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r = .read) :
    let P := cutP (WireBridge.code md0 p H) (cal0 k)
    let X := cutY (WireBridge.run md0 p H Y) (cal0 k)
    Consistent P X ∧
    (∀ (used : (E0 → E0 → Prop) → E0 → Prop) (d : E0 → E0 → Prop) a b,
      used d a → used d b → P.programOrder a b → ¬d a b → X.cause a b) ∧
    P.access (X.readsFrom r)=.write ∧ P.address (X.readsFrom r)=P.address r ∧
    (∀ a, ¬X.cause a r ∧ ¬P.programOrder a r ∧ ¬Prune.Sync P X.readsFrom a r ∧
      ¬Prune.Path P X.readsFrom a r) ∧
    (∀ T, Consistent P T → ByteTighten.Links P q0 num0 cal0 T → T.cause (X.readsFrom r) r) := by
  intro P X
  have d := mixedData u fit h done fixed0 g
  have cuts := (canonicalExecution fixed0 g).cuts
  have valid : Consistent P X := cuts k
  refine ⟨valid,fun _ _ _ _ _ _ po _ => valid.programOrderCausal po,valid.rfIsWrite rd,
    valid.rfSameAddress rd,?_,?_⟩
  · intro a
    have absent : ¬X.cause a r := fun edge => d.silent _ _ edge.2.2 qr
    have path : ¬Prune.Path P X.readsFrom a r := fun trail => absent (Prune.forced valid trail)
    exact ⟨absent,fun po => path (.po po),fun sync => path (.sync sync),path⟩
  intro T ok links
  obtain ⟨live,full⟩ := _root_.W2.Mask.rd.mp rd
  exact (ByteTighten.linksIff ok).mp links _ _ ((ByteTighten.timeAtCut k).mpr
    ⟨live,(ByteTighten.timeAtQuiet d qr).mp (ByteTighten.retainRead d cuts qr full)⟩)

#assert_proof_axioms originalGap
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
