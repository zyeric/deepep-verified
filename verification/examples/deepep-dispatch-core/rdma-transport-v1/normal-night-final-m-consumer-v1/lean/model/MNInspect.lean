import MNIngress

/-! A live whole-word mask read is retained for skipped readers.
The raw no-copy statement is pushed back to the original trace
only through the supplied prefix. The extra eight metadata bytes
are a different family of accesses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 8300000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {d : D} {r : R} {f : F}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "z0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "ev0" => Carrier z0 q ⊕ Pulse.Node
local notation "cal0" => WireBridge.slice z0 q
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
local notation "P0" => WireBridge.code z0 q H
local notation "Y0" => WireBridge.run z0 q H Y
local notation "cut0" => maskP P0 (cal0 k)

local notation "quiet0" => ByteFace.mixedQuiet u fit h done q
local notation "seq0" => ByteFace.mixedSerial u fit h done q
local notation "pay0" => ByteTighten.requests P0 quiet0 seq0 cal0
local notation "both0" => Receipt.union (allRequests u fit h done q H X) pay0
local notation "arm0" => Receipt.code P0 both0
local notation "time0" => Receipt.cut cal0 both0
local notation "part0" => maskP arm0 (time0 k)
variable {V : Execution (Receipt.Event (Receipt.union (allRequests u fit h done q H X)
      (ByteTighten.requests (WireBridge.code (W2.Rise.model u fit h done) q H)
        (ByteFace.mixedQuiet u fit h done q) (ByteFace.mixedSerial u fit h done q)
        (WireBridge.slice (W2.Rise.model u fit h done) q)))) Nat}
local notation "C0" => Fuse.dataPart V

open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
local notation "ch0" => channels u h done fit
local notation "op0" => IngressLabel.event u fit h done
local notation "whole0" => maskP (added z0 q (Join.guarded u h.cold q m) H) (Live z0 q k)

def Inspected (v : Pair.Trace B) (q : Posting t) (H : Checks q → (z0).source.g.E)
    (Y : Execution (Carrier z0 q) Nat) (k : Nat)
    (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  let P := maskP (WireBridge.code z0 q H) (WireBridge.slice z0 q k)
  ∀ x : Checks q, ∃ d c s : D, ∃ r : Reader, ∃ land i : Nat,
    ∃ ticket : ((Consumer.plan ch0 d).chan c).T s,
    let a : Carrier z0 q ⊕ Pulse.Node := .inl (.inr x)
    let w : Carrier z0 q ⊕ Pulse.Node := .inl (.inl (H x))
    let value := (get ((Consumer.plan ch0 d).chan c).p s ticket.val).mask
    land < i ∧ (P.access w = .write ↔ land < k) ∧ (P.access a = .read ↔ i < k) ∧
      (i < k → Z.readsFrom a = w ∧ Z.readValue a = value) ∧
      (value.testBit r.val = false →
        (∀ op j, j < k → EveningC.Reuse.Access (v.channel c) d s r ticket.val op j →
          op = .metadata ∧ j = i) ∧
        ∀ b, P.access (.inl (.inl (op0 d c s (.take r true ticket b)))) = .other) ∧
      (value.testBit r.val = true →
        ∃ y : Visit t d m, probe y q = x ∧ y.clock.inspect = i ∧ i < y.clock.copy) ∧
      Y.readValue (.inr x) = value

theorem word (same : Viability.PairedSame v t n) (le : k ≤ n)
    (g : Resolved z0 q H Y) (log : Poll.Tape t m X) (ok : Consistent part0 V)
    (guard : StopsAt t m k X C0) (x : Checks q)
    (rd : (cut0).access (.inl (.inr x)) = .read) :
    (C0).readsFrom (.inl (.inr x)) = .inl (.inl (H x)) ∧
      (C0).readValue (.inl (.inr x)) = Y.readValue (.inr x) := by
  have agree := lateOnly u fit h done same le g log ok guard _ rd
  have exact0 := agree.resolve_right (by
    rintro ⟨_,_,_,_,_,_,_,_,bad,_⟩
    cases bad)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,row,_⟩ := g.recorded.checks x
  have src : (Y0).readsFrom (.inl (.inr x)) = .inl (.inl (H x)) :=
    congrArg Sum.inl row.joined.source
  exact ⟨exact0.1.trans src,exact0.2⟩

theorem inspected (same : Viability.PairedSame v t n) (le : k ≤ n)
    (g : Resolved z0 q H Y) (log : Poll.Tape t m X) (ok : Consistent part0 V)
    (guard : StopsAt t m k X C0) :
    Inspected u fit h done v q H Y k C0 := by
  unfold Inspected
  intro P x
  obtain ⟨d,c,s,r,j,land,i,ticket,rfl,mask,lt,write,read,_,miss,hit⟩ :=
    IngressAccess.checkAt u fit h done g.recorded x
  refine ⟨d,c,s,r,land,i,ticket,?_⟩
  intro a w value
  refine ⟨lt,write k,read k,?_,?_,?_,mask.symm⟩
  · intro arrived
    have cases0 := word u fit h done same le g log ok guard x ((read k).mpr arrived)
    exact ⟨cases0.1,cases0.2.trans mask.symm⟩
  · intro off
    obtain ⟨skip,never⟩ := miss ((congrArg (fun y : Nat => y.testBit r.val) mask.symm).trans off)
    refine ⟨?_,never k⟩
    intro op j early access
    exact skip op j (_root_.W2.Stream.copyAccess same access (Nat.lt_of_lt_of_le early le))
  intro on
  exact hit ((congrArg (fun y : Nat => y.testBit r.val) mask.symm).trans on)

#assert_proof_axioms word
#assert_proof_axioms inspected
#print axioms inspected
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
