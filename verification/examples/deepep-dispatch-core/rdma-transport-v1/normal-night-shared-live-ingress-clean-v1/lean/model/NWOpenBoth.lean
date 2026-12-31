import NWOpenLogical
import NWThread

/-! At a prefix cut select one comparison for the data and control
plane. Answers is equivalent to the local guard. Reports and logical
read observations require no such extra guard. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open EveningC (Read)
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {c : D} {w : Word} {l : L}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "source0" => _root_.W2.Stream.trace u.bytes cold p

local notation "mix" argH:arg => WireBridge.code model0 q argH
local notation "view0" => WireBridge.slice model0 q
local notation "strong0" argH:arg => allRequests u fit h done q argH X
local notation "arm0" argH:arg => Receipt.code (mix argH) (strong0 argH)
local notation "front0" argH:arg => Receipt.cut view0 (strong0 argH)

open Definite (QueueOrder Enforces Signals Reports)

structure AtOnce (cold : v.state 0 = Pair.initial B) (q : Posting t)
    (H : Checks q → (model0).source.g.E) (Y : Execution (Carrier model0 q) Nat)
    (k : Nat) {p : Posting v} (A : Execution (Event p) Nat)
    (X : Execution Pulse.Node Nat) (C : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) :
    Prop where
  consistent : Consistent (maskP (WireBridge.code model0 q H) (WireBridge.slice model0 q k)) C
  stable : WireBridge.Stable t m k C
  signals : Signals t m k C
  enforces : Enforces u fit h done q H k (Fuse.dataPart C)
  ordered : QueueOrder u fit h done q k C
  tables : ∀ d r s t' j, m ≤ k ∧ (Output.keys B d r)[j]? = some (s,t') ↔
    Reports u fit h done q H Y k C d r s t' j
  control : StopsAt t m k X C ↔ Answers u fit h done v q H k C
  data : ∀ i e, Touch model0 q cold k (p := p) i e →
    (prefixAt u.bytes cold p k).access i = .read →
    Touch model0 q cold k (A.readsFrom i) (Y.readsFrom e) ∧
    ∀ writer a, Read (maskP (WireBridge.code model0 q H) (WireBridge.slice model0 q k))
      C (.inl e) writer a ↔
      Live model0 q k e ∧ writer = .inl (Y.readsFrom e) ∧ a = A.readValue i

theorem together
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat} {E : Execution (Receipt.Event (strong0 H)) Nat}
    (obs : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads model0 q H Y) (binding : Binding same cold model0 q H Y)
    (le : k ≤ n) (reads : DataReads u fit h done cold q H Y k A)
    (log : Poll.Tape t m X) (ok : Consistent (maskP (arm0 H) ((front0 H) k)) E) :
    AtOnce u fit h done cold q H Y k A X (Fuse.dataPart E) := by
  obtain ⟨valid,stable,sig,enf,ord,table⟩ :=
    Definite.dataAt u fit h done obs.call.result log ok
  refine ⟨valid,stable,sig,enf,ord,table,answers_iff u fit h done raw binding le log ok,?_⟩
  intro i e touch rd
  obtain ⟨mapped,test⟩ := reads.2 i e touch rd
  exact ⟨mapped,test k _ valid⟩

def SameRun (cold : v.state 0 = Pair.initial B) (q : Posting t)
    (H : Checks q → (model0).source.g.E) (Y : Execution (Carrier model0 q) Nat)
    (b : Nat) {p : Posting v} (A : Execution (Event p) Nat) :=
  ∀ k, k ≤ b → DataReads u fit h done cold q H Y k A ∧
    ∀ X, Poll.Tape t m X →
      let R := allRequests u fit h done q H X
      let P := WireBridge.code model0 q H
      let U := WireBridge.slice model0 q
      ∀ E, Consistent (maskP (Receipt.code P R) (Receipt.cut U R k)) E →
        AtOnce u fit h done cold q H Y k A X (Fuse.dataPart E)

theorem sameRun
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat}
    {T : Execution (Event q) Nat}
    (obs : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads model0 q H Y) (binding : Binding same cold model0 q H Y)
    (le : b ≤ n) (attached : Linked model0 q H Y b cold A T) :
    SameRun u fit h done cold q H Y b A := by
  intro k bound0
  have reads := dataFromLink u fit h done obs attached k bound0
  refine ⟨reads,?_⟩
  intro X log R P U E ok
  exact together u fit h done obs raw binding (Nat.le_trans bound0 le) reads log ok

#assert_proof_axioms together
#assert_proof_axioms sameRun
#print axioms sameRun
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
