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

theorem putWrite {H : Checks p → (z0).source.g.E}
    (k : Nat) (d c s : D) (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) :
    (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.put i b))) = .write ↔
      Live z0 p k (.inl (op0 d c s (.put i b))) :=
  (_root_.W2.Mask.wr (P:=(added z0 p (Join.guarded u h.cold p n) H)) (s:=Live z0 p k) (i:=.inl (op0 d c s (.put i b)))).trans
    ⟨And.left, fun live => ⟨live,(IngressLabel.putLabel u fit h done d c s i b).1⟩⟩

#assert_proof_axioms putWrite

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
