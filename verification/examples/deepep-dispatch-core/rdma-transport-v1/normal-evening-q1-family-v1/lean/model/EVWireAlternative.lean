import EVWireValue
import EVWireCut

/-! A different execution of the very same cut program is allowed to
change all data reads, all coherence and all unobserved control results.
Only the active control numbers are supplied. The remaining obligation
for causal inclusion is exactly the underlying data graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {T : Execution (Carrier z p ⊕ Node) Nat}

local notation "mp0" => _root_.W2.Mask.program
local notation "mx0" => _root_.W2.Mask.execution
local notation "cutP" => mp0 (code z p H) (slice z p k)
local notation "cutX" => mx0 (run z p H Y) (slice z p k)
local notation "cutData" => mx0 Y (Live z p k)
local notation "cutWord" => mx0 (Pulse.run v n) (Pulse.live v n k)

def Observed (v : Pair.Trace B) (n k : Nat) {A : Type} (T : Execution (A ⊕ Node) Nat) :=
  ∀ r, Pulse.Reads v n r → Pulse.clock r ≤ k → T.readValue (.inr r) = Pulse.number v r

theorem forcedControl (ok : Consistent cutP T) (sample : Observed v n k T)
    (a b) (edge : (cutWord).cause a b) : T.cause (.inr a) (.inr b) := by
  obtain ⟨_,hit,read,rf⟩ := edge
  have seen : Pulse.clock b ≤ k := hit.1
  have got := (restoreAt read seen ok).mpr (sample _ read seen)
  rw [← rf]
  exact got.earlier

theorem transferAt (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (ok : Consistent cutP T) (sample : Observed v n k T) :
    (∀ a b, (cutX).cause a b → T.cause a b) ↔
      ∀ a b, (cutData).cause a b → T.cause (.inl a) (.inl b) := by
  constructor
  · exact fun all a b e => all _ _ ⟨e.1,e.2.1,Fuse.Path.one e.2.2⟩
  intro old a b edge
  have path := ((closed fixed0 g k).path a b).mp edge
  apply Fuse.Path.least path T.cause
  · rintro (x|w) (y|r) step
    · exact old x y step
    · exact ok.programOrderCausal step
    · exact ok.programOrderCausal step
    exact forcedControl ok sample w r step
  exact fun _ _ _ => ok.causeTrans

#assert_proof_axioms forcedControl
#assert_proof_axioms transferAt
#print axioms transferAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
