import MNSignal

/-! Original byte ingress and reuse in an augmented cut. The byte
laws do not need StopsAt, even in comparison executions that admit
no longer comparison. Timings refer to the retained calendar. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 9300000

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

def Ingress (v : Pair.Trace B) (q : Posting t) (H : Checks q → (z0).source.g.E)
    (Y : Execution (Carrier z0 q) Nat) (k : Nat)
    (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  let P := maskP (WireBridge.code z0 q H) (WireBridge.slice z0 q k)
  let Q := WireBridge.run z0 q H Y
  ∀ d c s : D, ∀ i : ((Consumer.plan ch0 d).chan c).T s, ∀ b : ByteIx,
    (P.access (.inl (.inl (op0 d c s (.put i b)))) = .write ↔
      v.Finished k ∨ ∃ r : Reader,
        P.access (.inl (.inl (op0 d c s (.take r true i b)))) = .read) ∧
    ∀ r : Reader,
      (P.access (.inl (.inl (op0 d c s (.take r false i b)))) = .read ↔
        v.Finished k ∧ 1536 ≤ b.val ∧ b.val < 1544) ∧
      (let a : Carrier z0 q ⊕ Pulse.Node := .inl (.inl (op0 d c s (.take r true i b)))
       P.access a = .read → Z.readsFrom a = Q.readsFrom a ∧ Z.readValue a = Q.readValue a) ∧
      ∀ j : ((Consumer.plan ch0 d).chan c).T s,
        ((Consumer.plan ch0 d).chan c).needed r s i b true →
        i.val < j.val →
        ((Consumer.plan ch0 d).chan c).slot s i = ((Consumer.plan ch0 d).chan c).slot s j →
        P.access (.inl (.inl (op0 d c s (.put j b)))) = .write →
        Z.cause (.inl (.inl (op0 d c s (.take r true i b))))
          (.inl (.inl (op0 d c s (.put j b))))

theorem ingress (same : Viability.PairedSame v t n) (le : k ≤ n)
    (g : Resolved z0 q H Y) (ok : Consistent part0 V) :
    Ingress u fit h done v q H Y k C0 := by
  have finish := Frame.finished same (same.1.trans h.cold) le
  have valid := Receipt.project ok
  have links := byteLinks u fit h done ok
  unfold Ingress
  intro P Q d c s i b
  refine ⟨?_,?_⟩
  · exact (IngressAccess.putWhenPayload u fit h done g.recorded k d c s i b).trans
      (or_congr finish.symm Iff.rfl)
  intro r
  refine ⟨?_,?_,?_⟩
  · exact (IngressAccess.nativeMeta u fit h done (p := q) (H := H) k d c s r i b).trans
      (and_congr finish.symm Iff.rfl)
  · intro a read
    have options := ByteFace.byteAlternatives u fit h done g.strength.fixed g.recorded
      valid links d c s r true i b read
    exact options.resolve_right (fun impossible => by cases impossible.1)
  intro j need earlier slot later
  have live : Live z0 q k (.inl (op0 d c s (.put j b))) := (_root_.W2.Mask.wr.mp later).1
  exact ByteFace.payloadProtect u fit h done g.recorded valid links d c s r i j b
    need earlier slot live

def Selected (q : Posting t) (H : Checks q → (z0).source.g.E)
    (Y : Execution (Carrier z0 q) Nat) (k : Nat)
    (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  let P := maskP (WireBridge.code z0 q H) (WireBridge.slice z0 q k)
  ∀ d, ∀ a : Visit t d m, ∀ j : (Consumer.plan ch0 d).Event a.row.r,
    DLayout.RowLink t m d a.row.r (Consumer.plan ch0 d) a.row.item j → ∀ b : ByteIx,
    let s := (Capture.origin (Consumer.plan ch0 d) j).1
    let i := Capture.index (Consumer.plan ch0 d) j
    let x : Carrier z0 q ⊕ Pulse.Node := .inl (.inl (op0 d j.1 s (.take a.row.r true i b)))
    let w : Carrier z0 q ⊕ Pulse.Node := .inl (.inl (op0 d j.1 s (.put i b)))
    (P.access x = .read ↔ a.clock.copy < k) ∧
      (a.clock.copy < k → P.access w = .write ∧ P.address w = P.address x ∧
        Z.readsFrom x = w ∧ Z.readValue x = P.writeValue w) ∧
      (BytePath z0 q H Y a b ↔ b.val < 1576)

theorem selected (same : Viability.PairedSame v t n) (le : k ≤ n)
    (g : Resolved z0 q H Y) (ok : Consistent part0 V) :
    Selected u fit h done q H Y k C0 := by
  have law := ingress u fit h done same le g ok
  unfold Selected
  intro P d a j link b s i x w
  obtain ⟨when0,source0,bound⟩ := IngressAccess.selectedByte u fit h done g.recorded a j link b
  refine ⟨when0 k,?_,bound⟩
  intro early
  obtain ⟨wr,eq,rf,val⟩ := source0 k early
  have read : P.access x = .read := (when0 k).mpr early
  have match0 := ((law d j.1 s i b).2 a.row.r).2.1 read
  have loc : P.address w = P.address x := congrArg Sum.inl eq
  have src : (Y0).readsFrom x = w := congrArg Sum.inl rf
  exact ⟨wr,loc,match0.1.trans src,match0.2.trans val⟩

#assert_proof_axioms ingress
#assert_proof_axioms selected
#print axioms selected
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
