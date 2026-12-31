import EVWireProject
import EVWireAlternative

/-! Apply a theorem about arbitrary alternatives of the data-cut program
to a chosen alternative of the mixed program. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open EveningC (Read)
open Entrance Channel FieldOrder Join
open Pulse (Node)
open Fuse (dataPart)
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
local notation "leftP" => mp0 (base z p H) (Live z p k)
local notation "leftX" => mx0 Y (Live z p k)

theorem projectAt (ok : Consistent cutP T) : Consistent leftP (dataPart T) :=
  Fuse.dataConsistent (P := base z p H) (Q := Pulse.code v n)
    (L := publish z p H) (R := observe z p H)
    (U := Live z p) (V := Pulse.live v n) (k := k) ok

theorem rfAt (ok : Consistent cutP T) {r} (read : (leftP).access r = .read) :
    T.readsFrom (.inl r) = .inl ((dataPart T).readsFrom r) :=
  Fuse.dataOrigin (P := base z p H) (Q := Pulse.code v n)
    (L := publish z p H) (R := observe z p H)
    (U := Live z p) (V := Pulse.live v n) (k := k) ok read

theorem readProjected (ok : Consistent cutP T) (r w : Carrier z p) (num : Nat) :
    Read cutP T (.inl r) (.inl w) num ↔ Read leftP (dataPart T) r w num := by
  constructor
  · intro e
    exact ⟨e.read,e.write,Sum.inl.inj e.same,e.earlier,
      Sum.inl.inj ((rfAt ok (r := r) e.read).symm.trans e.source),e.loaded,e.stored⟩
  intro e
  exact ⟨e.read,e.write,congrArg Sum.inl e.same,e.earlier,
    (rfAt ok e.read).trans (congrArg Sum.inl e.source),e.loaded,e.stored⟩

theorem inheritAt (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (ok : Consistent cutP T) (sample : Observed v n k T)
    (data : ∀ X, Consistent leftP X → ∀ a b, (leftX).cause a b → X.cause a b) :
    ∀ a b, (cutX).cause a b → T.cause a b :=
  (transferAt fixed0 g ok sample).mpr (data _ (projectAt ok))

#assert_proof_axioms projectAt
#assert_proof_axioms rfAt
#assert_proof_axioms readProjected
#assert_proof_axioms inheritAt
#print axioms readProjected
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
