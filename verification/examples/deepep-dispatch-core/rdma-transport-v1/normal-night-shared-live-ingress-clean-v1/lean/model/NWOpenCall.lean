import NWOpenBoth

/-! The receiver posting is chosen before the logical execution.
It supplies a receiver execution per logical input for all earlier
cuts. The physical reference, and even the legal full thread for
a tape, can be fixed before choosing any such execution. -/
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

open EveningC.SerialCut (program)

structure Shared (cold : v.state 0 = Pair.initial B) (n : Nat) (p : Posting v)
    (q : Posting t) (H : Checks q → (model0).source.g.E) (Y : Execution (Carrier model0 q) Nat) :
    Prop extends Coupled model0 q H Y n cold p q where
  finiteOn : ∀ b, b ≤ n → ∀ R, ∀ A : Execution (Event p) Nat,
    let s := _root_.W2.Stream.trace u.bytes cold p
    BuildsAt u cold p b R → Consistent (maskP (ordered (program s) R) (byCut s b)) A →
      Fragment u cold b A ∧ ∃ T : Execution (Event q) Nat,
        Linked model0 q H Y b cold A T ∧ SameRun u fit h done cold q H Y b A
  fullOn : ∀ R, ∀ A : Execution (Event p) Nat,
    Builds u cold p R →
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) A →
      LocalRun u cold R A ∧ Results u cold p R A ∧
      ∃ T : Execution (Event q) Nat, Linked model0 q H Y n cold A T ∧
        (FamilyAt u cold R A → FamilyAt u h.cold (steps u h.cold q) T) ∧
        SameRun u fit h done cold q H Y n A

theorem shared_iff
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat}
    (obs : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads model0 q H Y) (binding : Binding same cold model0 q H Y) :
    Cross.Keeps same p q ↔ Shared u fit h done cold n p q H Y := by
  constructor
  · intro kept
    have coupled := ((binding.compatible p).mp kept n (Nat.le_refl n)).2
    refine ⟨coupled,?_,?_⟩
    · intro b le R A s build ok
      obtain ⟨part,T,linked⟩ := coupled.fragment b le R A build ok
      exact ⟨part,T,linked,sameRun u fit h done obs raw binding le linked⟩
    intro R A build ok
    obtain ⟨run,fields,T,linked,family⟩ := coupled.complete R A build ok
    exact ⟨run,fields,T,linked,family,
      sameRun u fit h done obs raw binding (Nat.le_refl _) linked⟩
  intro yes
  exact (coupled_iff obs.call.result.strength.fixed obs.call.result.recorded
    same cold p q).mp yes.toCoupled

structure Threaded (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (q : Posting t) (H : Checks q → (model0).source.g.E) (Y : Execution (Carrier model0 q) Nat) :
    Prop extends Binding same cold model0 q H Y where
  hasTape : ∃ X, Poll.Tape t m X
  supplied : ∀ X, Poll.Tape t m X → Definite.CertifiedIssue u fit h done q H Y X
  one : ∀ X, Poll.Tape t m X →
    let R := allRequests u fit h done q H X
    let P := WireBridge.code model0 q H
    let U := WireBridge.slice model0 q
    let Q := WireBridge.run model0 q H Y
    ∃ E, Receipt.Series (Receipt.code P R) E (Receipt.cut U R) ∧
      let Z := Fuse.dataPart E
      Z.readsFrom = Q.readsFrom ∧ Z.readValue = Q.readValue ∧ Z.coherence = Q.coherence ∧
        (∀ a b, Q.cause a b → Z.cause a b) ∧
        (∀ k, StopsAt t m k X (maskX Z (U k))) ∧
        (∀ k, k ≤ n → Answers u fit h done v q H k (maskX Z (U k)))
  posting : ∀ p, Cross.Keeps same p q ↔ Shared u fit h done cold n p q H Y

theorem thread
    {H : Checks q → (model0).source.g.E} {Y : Execution (Carrier model0 q) Nat}
    (obs : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads model0 q H Y) (binding : Binding same cold model0 q H Y) :
    Threaded u fit h done same cold q H Y := by
  refine ⟨binding,⟨_,Poll.serialTape h.words⟩,
    fun _ => Definite.certifyIssue u fit h done obs.call.result,?_,
    fun _ => shared_iff u fit h done obs raw binding⟩
  intro X log R P U Q
  obtain ⟨E,s,src,val,co,edges,tests⟩ :=
    Definite.legalThread u fit h done obs.call.result log
  exact ⟨E,s,src,val,co,edges,tests,
    fun k le => answersFrom u fit h done raw binding le log (s.cuts k) (tests k)⟩

#assert_proof_axioms shared_iff
#assert_proof_axioms thread
#print axioms thread
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Prefix
