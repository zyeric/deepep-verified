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

theorem nativeMeta {H : Checks p → (z0).source.g.E}
    (k : Nat) (d c s : D) (r : Reader) (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) :
    (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.take r false i b))) = .read ↔
      v.Finished k ∧ 1536 ≤ b.val ∧ b.val < 1544 :=
  (_root_.W2.Mask.rd (P:=(added z0 p (Join.guarded u h.cold p n) H)) (s:=Live z0 p k) (r:=.inl (op0 d c s (.take r false i b)))).trans
    (and_congr (ByteFace.metadataLiveIff u fit h done p k d c s r i b)
      (IngressLabel.metadataRead u fit h done d c s r i b))

#assert_proof_axioms nativeMeta

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
