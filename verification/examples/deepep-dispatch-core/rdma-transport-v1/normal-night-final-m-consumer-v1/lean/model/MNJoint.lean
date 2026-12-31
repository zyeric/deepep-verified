import MNFrameRule
import NWOpenJoint
import NTGate

/-! One projection from one augmented cut. The additional tests look
only at the first missing version and causal order. An unfinished cut
satisfies them exactly when every active original RF and value agree.
The cut itself need not admit a consistent extension. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 7600000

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

def Matched (q : Posting t) (H : Checks q → (z0).source.g.E)
    (Y : Execution (Carrier z0 q) Nat) (k : Nat) (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  ∀ a, (maskP (WireBridge.code z0 q H) (WireBridge.slice z0 q k)).access a = .read →
    Z.readsFrom a = (WireBridge.run z0 q H Y).readsFrom a ∧
      Z.readValue a = (WireBridge.run z0 q H Y).readValue a

theorem observed {Z : Execution ev0 Nat} (ok : Matched u fit h done q H Y k Z) :
    WireBridge.Observed t m k Z := by
  intro a rd le
  exact (ok (.inr a) (_root_.W2.Mask.rd.mpr ⟨⟨le,.inr rd⟩,Pulse.rd.mpr rd⟩)).2

theorem byteLinks (ok : Consistent part0 V) :
    ByteTighten.Links cut0 quiet0 seq0 cal0 C0 := by
  intro a b link
  obtain ⟨right,original⟩ := (ByteTighten.nextAtCut k).mp link
  exact Receipt.forces ok (original.1.2 k right) right (.inr original)

/-- The same candidate supplies the byte links and every required
queue edge, even in the absence of an admissible longer comparison. -/
theorem window_iff (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (ok : Consistent part0 V) :
    StopsAt t m k X C0 ↔ ByteFace.AtWindow u fit h done q H k C0 := by
  obtain ⟨valid,_,_,_,enforced,_,_,test,_⟩ := Definite.pairedAt u fit h done g log ok
  exact ⟨fun yes => ⟨valid,byteLinks u fit h done ok,test.mp yes,enforced⟩,
    fun win => test.mpr win.2.2.1⟩

theorem exactOpen (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (ok : Consistent part0 V) (pending : ¬ t.Finished k) :
    StopsAt t m k X C0 ↔ Matched u fit h done q H Y k C0 := by
  constructor
  · intro guard
    exact ByteFace.unfinishedReads u fit h done g.strength.fixed g.recorded pending
      ((window_iff u fit h done g log ok).mp guard)
  intro yes
  obtain ⟨_,_,_,_,_,_,_,test,_⟩ := Definite.pairedAt u fit h done g log ok
  exact test.mpr (observed u fit h done yes)

theorem prefixExact (same : Viability.PairedSame v t n) (le : k ≤ n)
    (g : Resolved z0 q H Y) (log : Poll.Tape t m X) (ok : Consistent part0 V)
    (pending : ¬ v.Finished k) :
    StopsAt t m k X C0 ↔ Matched u fit h done q H Y k C0 :=
  exactOpen u fit h done g log ok
    (fun end0 => pending ((Frame.finished same (same.1.trans h.cold) le).mpr end0))

/-- The precise remaining type of a possible discrepancy, never a
per-lane exception at an unfinished cut. -/
theorem lateOnly (same : Viability.PairedSame v t n) (le : k ≤ n)
    (g : Resolved z0 q H Y) (log : Poll.Tape t m X) (ok : Consistent part0 V)
    (guard : StopsAt t m k X C0) (a : ev0) (read : (cut0).access a = .read) :
    ((C0).readsFrom a = (Y0).readsFrom a ∧ (C0).readValue a = (Y0).readValue a) ∨
      (v.Finished k ∧ ByteFace.LateMask u fit h done q a ((C0).readsFrom a)) := by
  have result := ByteFace.onlyLateMask u fit h done g.strength.fixed g.recorded
    ((window_iff u fit h done g log ok).mp guard) read
  exact result.imp_right fun residual =>
    ⟨(Frame.finished same (same.1.trans h.cold) le).mpr residual.1,residual.2⟩

#assert_proof_axioms observed
#assert_proof_axioms byteLinks
#assert_proof_axioms window_iff
#assert_proof_axioms exactOpen
#assert_proof_axioms prefixExact
#assert_proof_axioms lateOnly
#print axioms lateOnly
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
