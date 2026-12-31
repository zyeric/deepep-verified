import NWOpenStep
import NWPairAt

/-! Add any other set of publication requirements. Rebuild the
private notification events for the smaller interface in a proof,
preserving every field on the entire original event domain. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open EveningC (Read)
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {c : D} {w : Word} {l : L}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "source0" => _root_.W2.Stream.trace u.bytes cold p

local notation "mix" argH:arg => WireBridge.code model0 q argH
local notation "view0" => WireBridge.slice model0 q
local notation "strong0" argH:arg => allRequests u fit h done q argH X
local notation "arm0" argH:arg => Receipt.code (mix argH) (strong0 argH)
local notation "front0" argH:arg => Receipt.cut view0 (strong0 argH)

local notation "combined0" argH:arg argR:arg => Receipt.union (strong0 argH) argR

theorem fromJoint
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat} {R : Carrier model0 q ⊕ Pulse.Node → Carrier model0 q ⊕ Pulse.Node → Prop} {V : Execution (Receipt.Event (combined0 H R)) Nat}
    (shared : SameRun u fit h done cold q H Y n A) (le : k ≤ n)
    (log : Poll.Tape t m X)
    (ok : Consistent (maskP (Receipt.code (mix H) (combined0 H R))
      (Receipt.cut view0 (combined0 H R) k)) V) :
    Receipt.PaidAt view0 k R (Fuse.dataPart V) ∧
      AtOnce u fit h done cold q H Y k A X (Fuse.dataPart V) :=
  ⟨fun _ _ left right => (Receipt.visiblePair ok left right).2,
    (shared k le).2 X log _ (Receipt.leftAt ok)⟩

theorem seriesJoint
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat} {R : Carrier model0 q ⊕ Pulse.Node → Carrier model0 q ⊕ Pulse.Node → Prop} {V : Execution (Receipt.Event (combined0 H R)) Nat}
    (shared : SameRun u fit h done cold q H Y n A)
    (log : Poll.Tape t m X)
    (s : Receipt.Series (Receipt.code (mix H) (combined0 H R)) V (Receipt.cut view0 (combined0 H R)))
    (stop : Definite.Stops t m X (Fuse.dataPart V)) :
    Receipt.Series (mix H) (Fuse.dataPart V) view0 ∧ Receipt.Bound R (Fuse.dataPart V) ∧
      ∀ k, k ≤ n →
        let C := maskX (Fuse.dataPart V) (view0 k)
        AtOnce u fit h done cold q H Y k A X C ∧ Answers u fit h done v q H k C := by
  have tests := (Definite.testsForJoint u fit h done log s).2.1.mp stop
  obtain ⟨base,_,other⟩ := Receipt.split s
  refine ⟨base,(Receipt.forget other).2,?_⟩
  intro k le C
  have both := (fromJoint u fit h done shared le log (s.cuts k)).2
  exact ⟨both,both.control.mp (tests k)⟩

#assert_proof_axioms fromJoint
#assert_proof_axioms seriesJoint
#print axioms seriesJoint
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
