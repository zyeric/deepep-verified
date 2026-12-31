import EVIngressCut
import EVIngressPast
import EVByteMetadata
import EVPayload

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess

open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join

set_option maxRecDepth 65536
set_option maxHeartbeats 185000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "z0" => W2.Rise.model u fit h done
local notation "b0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "parts0" => Original.parts b0 (Entrance.run b0)

variable {p : Posting v}

/-- The recorded restriction already determines the backing byte writer
    and its value for an actual take. This uses no causal premise. -/
theorem backsTake {H : Checks p → (z0).source.g.E} {Y : Execution (Carrier z0 p) Nat}
    (g : Join.Recorded z0 p H Y) (k : Nat) (d c s : D) (r : Reader)
    (data : Bool) (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx)
    (rd : (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.take r data i b))) = .read) :
    let x : Carrier z0 p := .inl (op0 d c s (.take r data i b))
    let w : Carrier z0 p := .inl (op0 d c s (.put i b))
    (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access w = .write ∧ (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).address w = (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).address x ∧
      (maskX Y (Live z0 p k)).readsFrom x = w ∧ (maskX Y (Live z0 p k)).readValue x = (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).writeValue w := by
  intro x w
  have rf : (maskX Y (Live z0 p k)).readsFrom x = w :=
    (g.actual.physicalData (op0 d c s (.take r data i b))).1.trans
      (congrArg Sum.inl (IngressLabel.takeLabel u fit h done d c s r data i b).2.2.2)
  have ok := g.actual.restriction k
  have left := ok.rfIsWrite rd
  have right := ok.rfSameAddress rd
  rw [rf] at left right
  exact ⟨left,right,rf,
    (ok.valueAgreement rd).trans (congrArg (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).writeValue rf)⟩

#assert_proof_axioms backsTake

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
