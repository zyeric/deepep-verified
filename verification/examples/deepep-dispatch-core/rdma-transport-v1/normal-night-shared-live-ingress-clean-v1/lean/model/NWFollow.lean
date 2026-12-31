import MNPollEnd
import NWCall

/-! Use the same pre-completion polling graph to choose the anchors
and identify the selected native operation in all admissible projected
graphs, at every cut. The endpoint's clock is not supplied. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Definite (CertifiedIssue allRequests Stops)
set_option maxRecDepth 65536
set_option maxHeartbeats 4300000
variable {B : Launch} {v : Pair.Trace B} {m n i j : Nat}
    {p : Posting v} {X : Execution Pulse.Node Nat}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)

variable (h : Provider v m) (done : v.Finished m)
local notation "model0" => W2.Rise.model u fit h done

def RoutedReads (p : Posting v) (H : Checks p → (model0).source.g.E)
    (Y : Execution (Carrier model0 p) Nat) (X : Execution Pulse.Node Nat) :=
  let P := WireBridge.code model0 p H
  let U := WireBridge.slice model0 p
  let L := Poll.part v X m
  let R := allRequests u fit h done p H L
  ∀ c i w l, AtRead (v.channel c) i w l →
    ∃ j, X.readsFrom (.get c w i l) = .put c w j ∧ NativeBirth v i c w l j ∧
      (∀ k t, Hit model0 p H Y k i c w l t ↔ i < k ∧ t = j) ∧
      ∀ E, Receipt.Series (Receipt.code P R) E (Receipt.cut U R) →
        Stops v m L (Fuse.dataPart E) →
        ∀ k writer val, EveningC.Read (_root_.W2.Mask.program P (U k))
          (_root_.W2.Mask.execution (Fuse.dataPart E) (U k)) (.inr (.get c w i l)) writer val ↔
          i < k ∧ writer = .inr (.put c w j) ∧ val = (v.channel c).values i w l

theorem routedReads {H : Checks p → (model0).source.g.E}
    {Y : Execution (Carrier model0 p) Nat}
    (s : Poll.Stream v X) (raw : OriginalReads model0 p H Y)
    (cert : CertifiedIssue u fit h done p H Y (Poll.part v X m)) :
    RoutedReads u fit h done p H Y X := by
  intro c i w l ask
  obtain ⟨j,rf,_,native,hit,_⟩ := connect s raw c i w l ask
  obtain ⟨_,_,_,active,_⟩ := raw c i w l ask
  have id0 := (s.sameVersion (c := c) ask).symm.trans rf
  refine ⟨j,rf,native,hit,?_⟩
  intro E valid stop k writer val
  have table := (cert.control E valid).mp stop k (.get c w i l) writer val
  rw [id0] at table
  exact table.trans ⟨fun x => x.2,fun x => ⟨⟨active,ask⟩,x⟩⟩

#assert_proof_axioms routedReads
#print axioms routedReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
