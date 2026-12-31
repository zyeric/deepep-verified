import NWAt
import NWThread
import NWPair

/-! Additional requests, including ingress checks, are interpreted
on exactly the same projection. A distinct comparison per cut is
allowed here. No assumption that the comparison extends. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "base0" => Carrier model0 p ⊕ Node
local notation "sub0" => _root_.W2.Mask.execution
local notation "cut0" => _root_.W2.Mask.program

variable {X : Execution Node Nat}
local notation "origin" argH:arg => WireBridge.code model0 p argH
local notation "times" => slice model0 p
local notation "plan0" argH:arg => requests u fit h done p argH X
local notation "strong0" argH:arg => Receipt.code (origin argH) (plan0 argH)
local notation "date0" argH:arg => Receipt.cut times (plan0 argH)
local notation "ref0" argH:arg argY:arg => WireBridge.run model0 p argH argY
local notation "clip" t:arg i:arg => sub0 t (times i)

local notation "need0" argH:arg => allRequests u fit h done p argH X
local notation "armed0" argH:arg => Receipt.code (origin argH) (need0 argH)
local notation "when0" argH:arg => Receipt.cut times (need0 argH)

local notation "joint0" argH:arg argR:arg => Receipt.union (need0 argH) argR

local notation "extra0" argH:arg argR:arg => Receipt.code (origin argH) (joint0 argH argR)
local notation "all0" argH:arg argR:arg => Receipt.cut times (joint0 argH argR)

theorem pairedAt
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {R : base0 → base0 → Prop} {V : Execution (Receipt.Event (joint0 H R)) Nat}
    (g : Resolved model0 p H Y)
    (log : Poll.Tape v n X) (ok : Consistent (cut0 (extra0 H R) ((all0 H R) k)) V) :
    let C := Fuse.dataPart V
    Consistent (cut0 (origin H) (times k)) C ∧ Receipt.PaidAt times k R C ∧
      WireBridge.Stable v n k C ∧ Signals v n k C ∧
      Enforces u fit h done p H k (Fuse.dataPart C) ∧ QueueOrder u fit h done p k C ∧
      (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
        Reports u fit h done p H Y k C d r s t j) ∧
      (StopsAt v n k X C ↔ Observed v n k C) ∧
      (StopsAt v n k X C ↔ ∀ r w a, Read (cut0 (origin H) (times k)) C (.inr r) w a ↔
        Pulse.Reads v n r ∧ Pulse.clock r ≤ k ∧
          w = .inr (Pulse.source v r) ∧ a = Pulse.number v r) := by
  have small := Receipt.leftAt ok
  obtain ⟨valid,stable,sig,edges,queue0,table⟩ := dataAt u fit h done g log small
  exact ⟨valid,fun _ _ l r => (Receipt.visiblePair ok l r).2,stable,sig,edges,
    queue0,table,arrivedAt u fit h done log small,cutTable u fit h done log small⟩

theorem testsForJoint
    {H : Checks p → (model0).source.g.E} {R : base0 → base0 → Prop} {V : Execution (Receipt.Event (joint0 H R)) Nat}
    (log : Poll.Tape v n X) (s : Receipt.Series (extra0 H R) V (all0 H R)) :
    (Stops v n X (Fuse.dataPart V) ↔ WireBridge.Window v n X (Fuse.dataPart V)) ∧
    (Stops v n X (Fuse.dataPart V) ↔
      ∀ k, StopsAt v n k X (clip (Fuse.dataPart V) k)) ∧
    (Stops v n X (Fuse.dataPart V) ↔
      ∀ k, Observed v n k (clip (Fuse.dataPart V) k)) := by
  have left := (Receipt.split s).2.1
  have gates := allTests u fit h done log left
  exact ⟨oneTest u fit h done left,gates,
    gates.trans (forall_congr' fun k => arrivedAt u fit h done log (left.cuts k))⟩

#assert_proof_axioms pairedAt
#assert_proof_axioms testsForJoint
#print axioms pairedAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
