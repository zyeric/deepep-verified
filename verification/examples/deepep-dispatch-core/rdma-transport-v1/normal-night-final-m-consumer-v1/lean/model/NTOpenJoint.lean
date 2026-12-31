import NTOpenSlice
import NTCall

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

/-- The relation parameter is fixed before every source run. Choosing the
    series is independent even of the length of a retained source run.
    The source events, byte effects and control answers share each cut. -/
def United (cold : v.state 0 = Pair.initial B) (n : Nat) (q : Posting t)
    (H : Checks q → (mdl).source.g.E) (Y : Execution (Carrier mdl q) Nat)
    (X : Execution Pulse.Node Nat) :=
  let P := WireBridge.code mdl q H
  let U := WireBridge.slice mdl q
  let Q := WireBridge.run mdl q H Y
  let R := Receipt.union (Definite.allRequests u fit h done q H X)
    (ByteTighten.requests P (mixedQuiet u fit h done q) (mixedSerial u fit h done q) U)
  let G := Receipt.code P R
  let history := Receipt.cut U R
  (∃ V, Receipt.Series G V history ∧
    let T := Fuse.dataPart V
    T.readsFrom = Q.readsFrom ∧ T.readValue = Q.readValue ∧ T.coherence = Q.coherence ∧
      (∀ a b, Q.cause a b → T.cause a b) ∧ Definite.Stops t m X T) ∧
  (∀ k, k ≤ n → ∀ E, Consistent (maskP G (history k)) E →
    let C := Fuse.dataPart E
    Snapshot u fit h done cold k q H Y X C ∧
    (Definite.StopsAt t m k X C ↔ Answers u fit h done v q H k C)) ∧
  ∀ V, Receipt.Series G V history → Definite.Stops t m X (Fuse.dataPart V) →
    let T := Fuse.dataPart V
    ∀ k, k ≤ n →
      let C := maskX T (U k)
      _root_.W2.Mask.Past T (U k) ∧ Snapshot u fit h done cold k q H Y X C ∧
        Answers u fit h done v q H k C

theorem togetherAt {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads mdl q H Y) (entry : Threaded u fit h done same cold q H Y)
    (log : Poll.Tape t m X) :
    United u fit h done cold n q H Y X := by
  unfold United
  intro P U Q R G history
  have fixed0 := whole.call.result.strength.fixed
  have g := whole.call.result.recorded
  have atK (k : Nat) (le : k ≤ n) (V : Execution (Receipt.Event R) Nat)
      (ok : Consistent (maskP G (history k)) V) :
      Snapshot u fit h done cold k q H Y X (Fuse.dataPart V) ∧
      (Definite.StopsAt t m k X (Fuse.dataPart V) ↔
        Answers u fit h done v q H k (Fuse.dataPart V)) :=
    ⟨snapshot u fit h done whole same cold le log ok,
      answers_iff u fit h done raw entry.toBinding le log (Receipt.leftAt ok)⟩
  refine ⟨?_,atK,?_⟩
  · obtain ⟨V,series,win,rf,rv,co,old,_⟩ := jointReference u fit h done fixed0 g log
    exact ⟨V,series,rf,rv,co,old,(Definite.testsForJoint u fit h done log series).1.mpr win⟩
  intro V series stop T k le C
  have tests := (Definite.testsForJoint u fit h done log series).2.1.mp stop
  obtain ⟨base,_,_⟩ := Receipt.split series
  obtain ⟨view,iff0⟩ := atK k le _ (series.cuts k)
  exact ⟨base.past k,view,iff0.mp (tests k)⟩

structure Complete (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (q : Posting t) (H : Checks q → (mdl).source.g.E) (Y : Execution (Carrier mdl q) Nat) :
    Prop where
  whole : Definite.Observations u fit h done q H Y
  reads : OriginalReads mdl q H Y
  fixed : ∀ J Z, BasisGraph mdl q J Z → H = J ∧ Y = Z
  bridge : Threaded u fit h done same cold q H Y
  streaming : ∀ X, Poll.Stream t X → UnionCall u fit h done q H Y X
  every : ∀ X, Poll.Tape t m X → United u fit h done cold n q H Y X

theorem completed {H : Checks q → (mdl).source.g.E} {Y : Execution (Carrier mdl q) Nat}
    (whole : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads mdl q H Y) (entry : Threaded u fit h done same cold q H Y)
    (fixed : ∀ J Z, BasisGraph mdl q J Z → H = J ∧ Y = Z) :
    Complete u fit h done same cold q H Y :=
  ⟨whole,raw,fixed,entry,fun _ stream =>
    joinCall u fit h done stream whole raw (connect stream raw) fixed,
    fun _ log => togetherAt u fit h done whole raw entry log⟩

#assert_proof_axioms togetherAt
#assert_proof_axioms completed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace.Open
