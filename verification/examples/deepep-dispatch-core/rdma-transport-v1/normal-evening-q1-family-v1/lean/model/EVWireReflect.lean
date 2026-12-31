import EVWireData
import EVWireBounds

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting Event Issue)
open _root_.W2.Mask (rd wr)
open EveningC (Read)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {r w : Carrier z p} {value : Nat}

local notation "oldP" => base z p H
local notation "newP" => code z p H
local notation "newX" => run z p H Y
local notation "both" => slice z p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem dataRead_iff (t : Attached z p H Y) :
    Read newP newX (.inl r) (.inl w) value ↔ Read oldP Y r w value := by
  refine ⟨?_,dataRead⟩
  intro hit
  have fixed : Fuse.anchor H w = w := by
    cases w with
    | inl => rfl
    | inr x =>
      have bad : (.read : CommVerify.EventGraph.Access) = .write := hit.write
      contradiction
  exact ⟨hit.read,hit.write,Sum.inl.inj hit.same,(t.leftExact w r fixed).mp hit.earlier,
    Sum.inl.inj hit.source,hit.loaded,hit.stored⟩

theorem dataReadAt_iff (t : Attached z p H Y) (k : Nat) :
    Read (maskP newP (both k)) (maskX newX (both k)) (.inl r) (.inl w) value ↔
    Read (maskP oldP (Live z p k)) (maskX Y (Live z p k)) r w value := by
  refine ⟨?_,dataReadAt k⟩
  intro hit
  have raw : Read newP newX (.inl r) (.inl w) value :=
    ⟨(rd.mp hit.read).2,(wr.mp hit.write).2,hit.same,hit.earlier.2.2,
      hit.source,hit.loaded,hit.stored⟩
  have old := (dataRead_iff t).mp raw
  exact ⟨rd.mpr ⟨hit.earlier.2.1,old.read⟩,wr.mpr ⟨hit.earlier.1,old.write⟩,
    old.same,⟨hit.earlier.1,hit.earlier.2.1,old.earlier⟩,old.source,old.loaded,old.stored⟩

/-- On this summand PO and coherence are literally the original relations.
Old causes persist. A new nonconflicting cause may leave an inspection. -/
theorem dataEdges (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (t : Attached z p H Y) (a b : Carrier z p) (k : Nat) :
    let P := maskP newP (both k)
    let X := maskX newX (both k)
    let D0 := maskP oldP (Live z p k)
    let T := maskX Y (Live z p k)
    (both k (.inl a) ↔ Live z p k a) ∧
    X.readsFrom (.inl a) = .inl (Y.readsFrom a) ∧ X.readValue (.inl a) = Y.readValue a ∧
    P.address (.inl a) = .inl (D0.address a) ∧ P.writeValue (.inl a) = D0.writeValue a ∧
    (P.programOrder (.inl a) (.inl b) ↔ D0.programOrder a b) ∧
    (X.coherence (.inl a) (.inl b) ↔ T.coherence a b) ∧
    (T.cause a b → X.cause (.inl a) (.inl b)) ∧
    (conflict oldP a b → (X.cause (.inl a) (.inl b) ↔ T.cause a b)) :=
  ⟨Iff.rfl,rfl,rfl,rfl,rfl,Iff.rfl,Iff.rfl,fun e => ⟨e.1,e.2.1,.one e.2.2⟩,
    Fuse.cutConflicts fixed0 g t k a b⟩

#assert_proof_axioms dataRead_iff
#assert_proof_axioms dataReadAt_iff
#assert_proof_axioms dataEdges
#print axioms dataReadAt_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
