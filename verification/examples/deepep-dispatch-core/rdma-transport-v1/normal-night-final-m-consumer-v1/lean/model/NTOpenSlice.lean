import NTSupport
import NTLimitAll
import NWOpenJoint
import NTLocal

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC.Reuse (Access)
set_option maxRecDepth 65536
set_option maxHeartbeats 320000

variable {B : Launch} {v t : Pair.Trace B} {n m k : Nat}
  {d c s : D} {r : Reader} {j i : Nat} {q : Posting t} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "mdl" => W2.Rise.model u fit h done
local notation "orig" => channels u h done fit
local notation "op" => IngressLabel.event u fit h done
local notation "sumE" => Carrier mdl q ⊕ Pulse.Node
local notation "dates" => WireBridge.slice mdl q
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "prog" J:arg => WireBridge.code mdl q J
open Midnight Midnight.Prefix
open FieldOrder.Crossing
open CommVerify.DeepEP.Normal (F)
variable {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {X : Execution Pulse.Node Nat} {b : Nat}
local notation "joins" J:arg => Receipt.union (Definite.allRequests u fit h done q J X)
  (ByteTighten.requests (prog J) (mixedQuiet u fit h done q) (mixedSerial u fit h done q) dates)
local notation "book" J:arg => Receipt.code (prog J) (joins J)
local notation "ticks" J:arg => Receipt.cut dates (joins J)

/-- This is a predicate on one execution at one cut. It includes
    constraints from the original events of v and quantifies over
    every matching source execution. The caller can keep its own
    source execution for every cut up to b. -/
structure Snapshot (cold : v.state 0 = Pair.initial B) (k : Nat) (q : Posting t)
    (H : Checks q → (mdl).source.g.E) (Y : Execution (Carrier mdl q) Nat)
    (X : Execution Pulse.Node Nat) (C : Execution (Carrier mdl q ⊕ Pulse.Node) Nat) : Prop where
  inventory : Inventory u fit h done v k q H
  support : Footprint u fit h done v k q H
  gates : Decisions v k
  bytes : TraceReads u fit h done v k q H Y C
  capture : DataCut u fit h done q H k C
  reuse : Paid u fit h done v k q H C
  original : ∀ p : Posting v, ∀ b, k ≤ b → ∀ A : Execution (Event p) Nat,
    SameRun u fit h done cold q H Y b A → AtOnce u fit h done cold q H Y k A X C
  paths : ∀ d, ∀ x : Visit t d m, Journey u fit h done q H k C x ∧
    ∃ j : (Consumer.plan orig d).Event x.row.r,
      DLayout.RowLink t m d x.row.r (Consumer.plan orig d) x.row.item j ∧
      ∀ z : ByteIx, ∀ f w : F, Spans u fit h done q H Y k C x j z f w
  masks : ∀ d c s r j i, Access (v.channel c) d s r j .metadata i → i < k →
    ∃ x : Checks q, CheckKey x d c s r j ∧ (∀ y, CheckKey y d c s r j → y=x) ∧
      let a : Carrier mdl q ⊕ Pulse.Node := .inl (.inr x)
      (v.channel c).event d r i = some (.inspect s j (j%4) (C.readValue a)) ∧
      EveningC.Read (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k))
        C a (.inl (.inl (H x))) (Y.readValue (.inr x)) ∧
      (C.readValue a).testBit r.val = ((B.slice c).cfg d r).routed s j ∧
      ((C.readValue a).testBit r.val = false →
        ¬ Occurred v k d c s r j .copy ∧ ¬ Occurred v k d c s r j .wait)
  allReads : (Definite.StopsAt t m k X C ∧ NextLimit u fit h done q H k C) ↔
    AllReads u fit h done q H Y k C
  unfinished : ¬ v.Finished k →
    (Definite.StopsAt t m k X C ↔
      ∀ a, (maskP (WireBridge.code mdl q H) (WireBridge.slice mdl q k)).access a=.read →
        C.readsFrom a=(WireBridge.run mdl q H Y).readsFrom a ∧
        C.readValue a=(WireBridge.run mdl q H Y).readValue a)

theorem snapshot {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (le : k ≤ n) (log : Poll.Tape t m X)
    {V : Execution (Receipt.Event (joins H)) Nat}
    (valid : Consistent (maskP (book H) ((ticks H) k)) V) :
    Snapshot u fit h done cold k q H Y X (Fuse.dataPart V) := by
  obtain ⟨ok,links,enf,_⟩ := combinedSlice u fit h done log valid
  have cap : DataCut u fit h done q H k (Fuse.dataPart V) := ⟨ok,links,enf⟩
  have inv := inventory u fit h done whole.call.result.recorded same cold le
  refine ⟨inv,footprint u fit h done inv same cold le,
    decisions cold k,readTrace u fit h done whole same le cap,
    cap,paid u fit h done whole same cold le cap,?_,?_,?_,allIff u fit h done whole log valid,?_⟩
  · intro p b end0 A chosen
    exact (fromJoint u fit h done chosen end0 log valid).2
  · intro d x
    let control := Provided.ledger (orig d) (rings u h done fit d)
    have walk := DLayout.aligned (u.bytes d) (Provided.layout (orig d))
      h.cold done.complete control.votes
    obtain ⟨j,link,_⟩ := Capture.locate walk x.row
    exact ⟨journey u fit h done whole ok x,j,link,spans u fit h done whole cap x j link⟩
  · intro d c s r j i actual lt
    obtain ⟨x,key,one,each⟩ :=
      everyMask u fit h done whole (Cross.shorter same le) (Nat.le_refl k) actual lt
    exact ⟨x,key,one,each _ ok⟩
  intro early
  exact openTableIff u fit h done whole log (fun late => early ((finishes cold h.cold same le).mp late)) valid

#assert_proof_axioms snapshot
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
