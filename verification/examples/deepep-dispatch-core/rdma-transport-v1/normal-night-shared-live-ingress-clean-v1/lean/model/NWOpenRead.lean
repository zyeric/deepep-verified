import MNPrefix
import NWCut

/-! Decode arbitrary live responses back onto the uncompleted trace.
The comparison is only a single cut and may have arbitrary extra
causes consistent with the one guard per active control load. -/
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

def Answers (v : Pair.Trace B) (q : Posting t) (H : Checks q → (model0).source.g.E)
    (k : Nat) (C : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) :=
  ∀ c i w l writer a, Read (maskP (WireBridge.code model0 q H) (WireBridge.slice model0 q k))
      C (.inr (.get c w i l)) writer a ↔
    i < k ∧ AtRead (v.channel c) i w l ∧ a = (v.channel c).values i w l ∧
      ∃ j, writer = .inr (.put c w j) ∧ NativeBirth v i c w l j

theorem answersFrom
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat} {E : Execution (Receipt.Event (strong0 H)) Nat}
    (raw : OriginalReads model0 q H Y)
    (binding : Binding same cold model0 q H Y) (le : k ≤ n)
    (log : Poll.Tape t m X) (ok : Consistent (maskP (arm0 H) ((front0 H) k)) E)
    (stop : StopsAt t m k X (Fuse.dataPart E)) :
    Answers u fit h done v q H k (Fuse.dataPart E) := by
  intro c i w l writer val
  rw [(Definite.cutTable u fit h done log ok).mp stop]
  constructor
  · rintro ⟨rd,seen,rf,rv⟩
    have lt : i < k := seen
    have active : Pulse.Reads t n (.get c w i l) := ⟨Nat.lt_of_lt_of_le lt le,rd.2⟩
    obtain ⟨j,born,_⟩ := raw c i w l rd.2
    have first := (binding.original k le i c w l j).mp
      (hit_iff.mpr ⟨lt,rd.1,rd.2,born⟩)
    have old := (Pulse.readSame same _).mpr active
    have src := Pulse.source_iff.mpr ((nativeBirth_iff h.cold).mp born)
    exact ⟨lt,first.2.1,rv.trans (Pulse.sourceSame same old).2.symm,
      j,rf.trans (congrArg Sum.inr src),first.2.2⟩
  rintro ⟨lt,ask,rv,j,rf,native⟩
  have old : Pulse.Reads v n (.get c w i l) := ⟨Nat.lt_of_lt_of_le lt le,ask⟩
  have actual := hit_iff.mp ((binding.original k le i c w l j).mpr ⟨lt,ask,native⟩)
  have src := Pulse.source_iff.mpr ((nativeBirth_iff h.cold).mp actual.2.2.2)
  exact ⟨⟨actual.2.1,actual.2.2.1⟩,lt,rf.trans (congrArg Sum.inr src.symm),
    rv.trans (Pulse.sourceSame same old).2⟩

theorem answers_iff
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat} {E : Execution (Receipt.Event (strong0 H)) Nat}
    (raw : OriginalReads model0 q H Y)
    (binding : Binding same cold model0 q H Y) (le : k ≤ n)
    (log : Poll.Tape t m X) (ok : Consistent (maskP (arm0 H) ((front0 H) k)) E) :
    StopsAt t m k X (Fuse.dataPart E) ↔ Answers u fit h done v q H k (Fuse.dataPart E) := by
  refine ⟨answersFrom u fit h done raw binding le log ok,?_⟩
  intro all
  apply (Definite.arrivedAt u fit h done log ok).mpr
  intro r rd seen
  cases r with
  | put => exact False.elim rd
  | get c w i l =>
    have lt : i < k := seen
    obtain ⟨j,born,_⟩ := raw c i w l rd.2
    have first := (binding.original k le i c w l j).mp
      (hit_iff.mpr ⟨lt,rd.1,rd.2,born⟩)
    have old : Pulse.Reads v n (.get c w i l) := ⟨Nat.lt_of_lt_of_le lt le,first.2.1⟩
    exact ((all c i w l (.inr (.put c w j)) _).mpr
      ⟨lt,first.2.1,(Pulse.sourceSame same old).2.symm,j,rfl,first.2.2⟩).loaded

#assert_proof_axioms answersFrom
#assert_proof_axioms answers_iff
#print axioms answers_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
