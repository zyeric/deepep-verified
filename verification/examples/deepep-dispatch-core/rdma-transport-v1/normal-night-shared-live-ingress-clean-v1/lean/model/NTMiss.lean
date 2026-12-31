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

private theorem inactiveAtCut {E A V : Type} (P : Program E A V) (s : E → Prop) (x : E)
    (no : P.access x = .other) : (_root_.W2.Mask.program P s).access x = .other := by
  by_cases yes : s x <;> simp [_root_.W2.Mask.program,yes,no]

/-- Even a completed cut keeps a payload miss inactive. Native metadata is
    a separate operation with a separate byte range and calendar. -/
theorem nativeMiss {H : Checks p → (z0).source.g.E}
    (k : Nat) (d c s : D) (r : Reader) (i : ((Consumer.plan b0 d).chan c).T s)
    (off : (get ((Consumer.plan b0 d).chan c).p s i.val).mask.testBit r.val = false) :
    ∀ b : ByteIx, (maskP (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k)).access (.inl (op0 d c s (.take r true i b))) = .other := by
  intro b
  have inactive : ¬ ((Consumer.plan b0 d).chan c).needed r s i b true := by
    change ¬ (get ((Consumer.plan b0 d).chan c).p s i.val).mask.testBit r.val = true
    rw [off]
    decide
  have native := (IngressLabel.takeOther u fit h done d c s r true i b).mpr inactive
  have access : ((added z0 p (Join.guarded u h.cold p n) H)).access (.inl (op0 d c s (.take r true i b))) = .other := native
  exact inactiveAtCut (added z0 p (Join.guarded u h.cold p n) H) (Live z0 p k) (.inl (op0 d c s (.take r true i b))) access

#assert_proof_axioms inactiveAtCut
#assert_proof_axioms nativeMiss

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressAccess
