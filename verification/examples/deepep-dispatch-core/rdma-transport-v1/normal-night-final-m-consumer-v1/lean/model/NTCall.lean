import NTMerged
import NTInspection
import NTInlet
import MNPollEnd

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
local notation "num0" => mixedSerial u fit h done p
local notation "q0" => mixedQuiet u fit h done p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

open Midnight
open CommVerify.DeepEP.Normal (F)

/-- Retain all instances on the same reference as the chosen
    synchronization. The mixed execution quantifier follows posting. -/
structure UnionCall (q : Posting v) (J : Checks q → (md0).source.g.E)
    (Z : Execution (Carrier md0 q) Nat) (L : Execution Pulse.Node Nat) : Prop where
  actual : Definite.Observations u fit h done q J Z
  original : OriginalReads md0 q J Z
  connected : Connected L md0 q J Z
  unique : ∀ K V, BasisGraph md0 q K V → J=K ∧ Z=V
  inspections : ∀ x : Checks q, Inspected u fit h done q J Z x
  packet : ∀ d, ∀ x : Visit v d n, SourceVisit.Actions md0 q J Z x ∧ SourceVisit.Packet md0 q J Z x ∧
    ∀ b : ByteIx, BytePath md0 q J Z x b ↔ b.val < 1576
  rowAccess : ∀ d, ∀ x : Visit v d n,
    ∃ j : (Consumer.plan ch0 d).Event x.row.r,
      DLayout.RowLink v n d x.row.r (Consumer.plan ch0 d) x.row.item j ∧
      ∀ k T, DataCut u fit h done q J k T → ∀ b : ByteIx, ∀ f t : F,
        Spans u fit h done q J Z k T x j b f t
  existsProjection :
    let R := WireBridge.run md0 q J Z
    ∃ T, Paired u fit h done q J (Poll.part v L n) T ∧ T.readsFrom=R.readsFrom ∧
      T.readValue=R.readValue ∧ T.coherence=R.coherence ∧ (∀ i j, R.cause i j → T.cause i j)
  options :
    let s := WireBridge.slice md0 q
    let P := WireBridge.code md0 q J
    let R := WireBridge.run md0 q J Z
    ∀ k a, (cutP P (s k)).access a=.read → ∀ w,
      (∃ T, Paired u fit h done q J (Poll.part v L n) T ∧ T.readsFrom a=w) ↔
        w=R.readsFrom a ∨ (v.Finished k ∧ LateMask u fit h done q a w)
  consumers :
    let s := WireBridge.slice md0 q
    let P := WireBridge.code md0 q J
    let R := WireBridge.run md0 q J Z
    ∀ T, Paired u fit h done q J (Poll.part v L n) T → ∀ k,
      let U := cutY T (s k)
      _root_.W2.Mask.Past T (s k) ∧ AtWindow u fit h done q J k U ∧ WireBridge.Stable v n k U ∧
      (∀ d, ∀ x : Visit v d n, Journey u fit h done q J k U x) ∧
      (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
        Definite.HostRows u fit h done q J Z k U d r s t j) ∧
      (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
        Definite.Reports u fit h done q J Z k U d r s t j) ∧
      (∀ a, (cutP P (s k)).access a = .read →
        (U.readsFrom a=R.readsFrom a ∧ U.readValue a=R.readValue a) ∨
        (v.Finished k ∧ LateMask u fit h done q a (U.readsFrom a)))

theorem joinCall {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    {L : Execution Pulse.Node Nat} (stream : Poll.Stream v L)
    (whole : Definite.Observations u fit h done p H Y) (original : OriginalReads md0 p H Y)
    (connected : Connected L md0 p H Y)
    (unique : ∀ J Z, BasisGraph md0 p J Z → H=J ∧ Y=Z) :
    UnionCall u fit h done p H Y L := by
  have fix0 := whole.call.result.strength.fixed
  have g := whole.call.result.recorded
  have log := stream.tape n
  have paths := (SourcePackage.atSource u fit h done fix0 g).2.1
  refine ⟨whole,original,connected,unique,inspected u fit h done whole,?_,?_,?_,?_,?_⟩
  · intro d x
    exact ⟨(paths d x).1,(paths d x).2,bytePath x g⟩
  · intro d x
    let control := Provided.ledger (ch0 d) (rings u h done fit d)
    have walk := DLayout.aligned (u.bytes d) (Provided.layout (ch0 d))
      h.cold done.complete control.votes
    obtain ⟨j,link,_⟩ := Capture.locate walk x.row
    exact ⟨j,link,fun _ _ atK => spans u fit h done whole atK x j link⟩
  · obtain ⟨T,both,rf,rv,co,old,_⟩ := mergedExists u fit h done fix0 g log
    exact ⟨T,both,rf,rv,co,old⟩
  · exact fun _ _ rd w => mergedIff u fit h done fix0 g log rd w
  exact fun _ both k => ⟨(mergedReads u fit h done fix0 g log both).1.1.past k,
    mergedAt u fit h done whole log both k⟩

variable {L : Execution Pulse.Node Nat} {f : Poll.Cursor}

/-- Fixed input, original trace and one stream, before the first
    completion index is chosen. No tape or posting is replaced. -/
theorem fromStream (cold : v.state 0 = Pair.initial B)
    (services : Transit.Scheduled v) (stream : Poll.Stream v L)
    (front : Poll.Frontier v L f) (scans : ∀ k, Ballot.Covered v k) :
    ∃ m, (∀ j, WithPolling u fit L v j → j=m) ∧
      ∃ call : Established u fit v m,
        let h0 := call.history.1.progress.readings m
        let first := call.history.1.progress.first
        ∀ q : Posting v, ∃ J Z, UnionCall u fit h0 first.1 q J Z L := by
  obtain ⟨m,⟨call,bind⟩,one⟩ := endToEndPolling u fit cold services stream front scans
  refine ⟨m,one,call,?_⟩
  intro h0 first q
  obtain ⟨J,Z,whole,original,connected,unique⟩ := bind q
  exact ⟨J,Z,joinCall u fit h0 first.1 stream whole original connected unique⟩

#assert_proof_axioms joinCall
#assert_proof_axioms fromStream
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
