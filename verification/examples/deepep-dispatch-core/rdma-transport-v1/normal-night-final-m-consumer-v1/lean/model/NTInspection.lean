import NTChain
import NTIngressAccess

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "ch0" => channels u h done fit
local notation "ev0" => IngressLabel.event u fit h done
local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

/-- Word probes are distinguished from the auxiliary eight metadata
    bytes. Even a miss executes an actual, time-indexed mask read. -/
def Inspected (q : Posting v) (J : Checks q → (md0).source.g.E)
    (Z : Execution (Carrier md0 q) Nat) (x : Checks q) :=
  let P := WireBridge.code md0 q J
  let S := WireBridge.slice md0 q
  ∃ d c s : D, ∃ r : Reader, ∃ j land i : Nat, ∃ ticket : ((Consumer.plan ch0 d).chan c).T s,
    ticket.val = j ∧ (get ((Consumer.plan ch0 d).chan c).p s ticket.val).mask = Z.readValue (.inr x) ∧
    land < i ∧
    (∀ k, (cutP P (S k)).access (.inl (.inl (J x))) = .write ↔ land < k) ∧
    (∀ k, (cutP P (S k)).access (.inl (.inr x)) = .read ↔ i < k) ∧
    (∀ k T, Consistent (cutP P (S k)) T → i < k →
      EveningC.Read (cutP P (S k)) T (.inl (.inr x)) (.inl (.inl (J x))) (Z.readValue (.inr x))) ∧
    ((Z.readValue (.inr x)).testBit r.val = false →
      NoCopy v d c s r j i ∧
      ∀ k b, (cutP P (S k)).access (.inl (.inl (ev0 d c s (.take r true ticket b)))) = .other) ∧
    ((Z.readValue (.inr x)).testBit r.val = true →
      ∃ a : Visit v d n, probe a q = x ∧ a.clock.inspect = i ∧ i < a.clock.copy)

theorem inspected {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (whole : Definite.Observations u fit h done p H Y) (x : Checks p) :
    Inspected u fit h done p H Y x := by
  have g := whole.call.result.recorded
  obtain ⟨d,c,s,r,j,land,i,ticket,ticketID,mask,ord,store,read,back,off,on⟩ :=
    IngressAccess.checkAt u fit h done g x
  refine ⟨d,c,s,r,j,land,i,ticket,ticketID,mask,ord,store,read,?_,off,on⟩
  intro k T ok hit
  have must := whole.matched k T ok x.val (.inr x) rfl ((read k).mpr hit)
  have origin : Y.readsFrom (.inr x) = .inl (H x) :=
    ((back k _ _).mpr ⟨rfl,rfl,hit⟩).source
  rw [origin] at must
  exact must

#assert_proof_axioms inspected
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
