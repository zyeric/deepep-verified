import NWSingle
import NWRealize
import EVFreeEnd

/-! The selected delivery and readback graph is the same for every test
at every cut of a posting. There is an extended witness for every native
log. Universal claims are over arbitrary legal extensions, and use the
single per-load exclusion only for exact control responses. -/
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

structure CertifiedIssue (p : Posting v) (H : Checks p → (model0).source.g.E)
    (Y : Execution (Carrier model0 p) Nat) (X : Execution Node Nat) : Prop where
  realized :
    let R := allRequests u fit h done p H X
    let Q := WireBridge.run model0 p H Y
    ∃ E, Receipt.Series (Receipt.code (WireBridge.code model0 p H) R)
        E (Receipt.cut (slice model0 p) R) ∧
      let Z := Fuse.dataPart E
      Z.readsFrom = Q.readsFrom ∧ Z.readValue = Q.readValue ∧ Z.coherence = Q.coherence ∧
        (∀ i j, Q.cause i j → Z.cause i j) ∧ Stops v n X Z
  data :
    let R := allRequests u fit h done p H X
    let P := WireBridge.code model0 p H
    let U := slice model0 p
    ∀ E, Receipt.Series (Receipt.code P R) E (Receipt.cut U R) →
      ∀ k, let C := sub0 (Fuse.dataPart E) (U k)
        Consistent (cut0 P (U k)) C ∧ WireBridge.Stable v n k C ∧ Signals v n k C ∧
        Enforces u fit h done p H k (Fuse.dataPart C) ∧ QueueOrder u fit h done p k C ∧
        (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
          Reports u fit h done p H Y k C d r s t j)
  control :
    let R := allRequests u fit h done p H X
    let P := WireBridge.code model0 p H
    let U := slice model0 p
    ∀ E, Receipt.Series (Receipt.code P R) E (Receipt.cut U R) →
      (Stops v n X (Fuse.dataPart E) ↔
        ∀ k r w a, Read (cut0 P (U k)) (sub0 (Fuse.dataPart E) (U k)) (.inr r) w a ↔
          Pulse.Reads v n r ∧ Pulse.clock r ≤ k ∧
          w = .inr (Pulse.source v r) ∧ a = Pulse.number v r)

theorem certifyIssue
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (g : Resolved model0 p H Y) (log : Poll.Tape v n X) :
    CertifiedIssue u fit h done p H Y X := by
  constructor
  · obtain ⟨s,_,src,val,co,old,cap⟩ := armedConcrete u fit h done g.strength.fixed g.recorded log
    exact ⟨_,s,src,val,co,old,(oneTest u fit h done s).mpr cap⟩
  · intro R P U E s k C
    obtain ⟨valid,hard,sig,co⟩ := armedCut u fit h done log (s.cuts k)
    have q0 := queueOfEdges u fit h done g valid hard
    exact ⟨valid,co,sig,hard,q0,(allQueries u fit h done g valid).mpr q0⟩
  intro R P U E s
  exact guards_iff u fit h done log s

#assert_proof_axioms certifyIssue
#print axioms certifyIssue
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
