import MNLimit
import MNInspect
import NTOpenJoint

/-! All original observations below the retained horizon. The guard
checks are conditions on the supplied comparison. A legal finite
comparison need not be a restriction of a global comparison. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 9500000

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

open _root_.Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix (AtOnce SameRun Answers)
def Rules (cold : v.state 0 = Pair.initial B) (n : Nat) (q : Posting t)
    (H : Checks q → (z0).source.g.E) (Y : Execution (Carrier z0 q) Nat) :=
  let P := WireBridge.code z0 q H
  let Q := WireBridge.run z0 q H Y
  let U := WireBridge.slice z0 q
  let R := ByteTighten.requests P (ByteFace.mixedQuiet u fit h done q)
    (ByteFace.mixedSerial u fit h done q) U
  ∀ X, Poll.Tape t m X →
    let J := Receipt.union (allRequests u fit h done q H X) R
    let D := Receipt.code P J
    let F := Receipt.cut U J
    (∀ V, Receipt.Series D V F →
      ((∀ k, Same (maskP D (F k)) (maskX V (F k)) (Receipt.lift J Q)) ↔
        Definite.Stops t m X (Fuse.dataPart V) ∧ ByteFace.Open.NextLimit u fit h done q H m (Fuse.dataPart V))) ∧
    ∀ k, k ≤ n → ∀ V, Consistent (maskP D (F k)) V →
      let C := Fuse.dataPart V
      let test := StopsAt t m k X C
      let answer := Same (maskP D (F k)) V (Receipt.lift J Q)
      ByteFace.Open.Snapshot u fit h done cold k q H Y X C ∧
      Ingress u fit h done v q H Y k C ∧ Selected u fit h done q H Y k C ∧
      (test ↔ Answers u fit h done v q H k C) ∧
      (test ↔ ByteFace.AtWindow u fit h done q H k C) ∧
      (¬ v.Finished k → (test ↔ answer)) ∧
      (answer ↔ test ∧ Ceiling u fit h done q H k C) ∧
      (test → Inspected u fit h done v q H Y k C ∧
        ∀ a, (maskP P (U k)).access a = .read →
          (C.readsFrom a = Q.readsFrom a ∧ C.readValue a = Q.readValue a) ∨
          (v.Finished k ∧ ByteFace.LateMask u fit h done q a (C.readsFrom a))) ∧
      (∀ p : Posting v, ∀ A : Execution (Event p) Nat, ∀ b, k ≤ b → b ≤ n →
        SameRun u fit h done cold q H Y b A →
          AtOnce u fit h done cold q H Y k A X C)

theorem rules (obs : Definite.Observations u fit h done q H Y) (raw : OriginalReads z0 q H Y)
    (bound : Prefix.Binding same cold z0 q H Y) : Rules u fit h done cold n q H Y := by
  have g := obs.call.result
  unfold Rules
  intro P Q U R X log J D F
  refine ⟨fun _ run => sparseSeries u fit h done obs log run,?_⟩
  intro k le V ok C test answer
  refine ⟨ByteFace.Open.snapshot u fit h done obs same cold le log ok,
    ingress u fit h done same le g ok,selected u fit h done same le g ok,
    Prefix.answers_iff u fit h done raw bound le log (Receipt.leftAt ok),
    window_iff u fit h done g log ok,
    fun wait => allOpen u fit h done same le g log ok wait,
    signal_iff u fit h done g log ok,?_,?_⟩
  · intro pass
    exact ⟨inspected u fit h done same le g log ok pass,lateOnly u fit h done same le g log ok pass⟩
  intro p A b early _ attached
  exact (Prefix.fromJoint u fit h done attached early log ok).2

#assert_proof_axioms rules
#print axioms rules
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
