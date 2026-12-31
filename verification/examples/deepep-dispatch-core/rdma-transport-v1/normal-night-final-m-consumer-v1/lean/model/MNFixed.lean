import MNRealized
import MNInletFrame
import MNCatalog
import NWFlow

/-! One continuation, one original reference and one shared comparison
projection. All compatible source postings, horizons and admissible
comparison inputs reuse them. In the full case the requested stream
is among the quantified polling executions. -/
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

structure Reference (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (q : Posting t) (H : Checks q → (z0).source.g.E) (Y : Execution (Carrier z0 q) Nat)
    (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :
    Prop extends Prefix.Threaded u fit h done same cold q H Y where
  observations : Definite.Observations u fit h done q H Y
  entry : ByteFace.Open.Complete u fit h done same cold q H Y
  samples : OriginalReads z0 q H Y
  unique : ∀ J U, BasisGraph z0 q J U → H = J ∧ Y = U
  realization : Supports u fit h done q H Y Z
  inventory : Frame.Coverage u fit h done v n (W2.Rise.model u fit h done) q H
  frame : Frame.Region u fit h done v n q H
  landing : Frame.Inlet u fit h done v n q H
  realizedAt : Realized u fit h done cold n q H Y Z
  localLaw : Rules u fit h done cold n q H Y
  stream : ∀ X, Poll.Stream t X → Connected X z0 q H Y ∧
    RoutedReads u fit h done q H Y X ∧ Poll.Tape t m (Poll.part t X m)

theorem reference {Z : Execution ev0 Nat}
    (same : Viability.PairedSame v t n) (cold : v.state 0 = Pair.initial B)
    (obs : Definite.Observations u fit h done q H Y)
    (raw : OriginalReads z0 q H Y) (only : ∀ J U, BasisGraph z0 q J U → H = J ∧ Y = U)
    (supports0 : Supports u fit h done q H Y Z) :
    Reference u fit h done same cold q H Y Z := by
  have base := obs.call.result
  have bound : Prefix.Binding same cold z0 q H Y :=
    ⟨Prefix.original cold same raw,
      fun _ => Prefix.keeps_iff same cold base.strength.fixed base.recorded⟩
  have armed := Prefix.thread u fit h done obs raw bound
  have law := rules u fit h done obs raw bound
  refine ⟨armed,obs,ByteFace.Open.completed u fit h done obs raw armed only,
    raw,only,supports0,Frame.coverage u fit h done same,
    Frame.region u fit h done base.strength.fixed same,
    Frame.inlet u fit h done base same,realized u fit h done supports0 law,law,?_⟩
  intro X s
  have tape := s.tape m
  exact ⟨connect s raw,routedReads u fit h done s raw (armed.supplied _ tape),tape⟩

/-- One chosen schedule supplies all n that it agrees with. Neither
the polling execution nor any receiver-side posting is used to select
a different schedule for the open prefix. -/
def AllSources (t : Pair.Trace B) (m : Nat) :=
  ∃ call : Established u fit t m,
    let h := call.history.1.progress.readings m
    let first := call.history.1.progress.first
    ∀ q : Posting t, ∃ H Y Z, ∀ v : Pair.Trace B, ∀ n,
      ∀ same : Viability.PairedSame v t n, ∀ cold : v.state 0 = Pair.initial B,
        Reference u fit h first.1 same cold q H Y Z

theorem allSources_iff : AllSources u fit t m ↔ Established u fit t m := by
  refine ⟨fun ⟨call,_⟩ => call,?_⟩
  intro call
  refine ⟨call,?_⟩
  intro atM first post
  obtain ⟨J,U,obs,raw,only⟩ := call.original post
  obtain ⟨Z,ok⟩ := simultaneous u fit atM first.1 obs.call.result
  exact ⟨J,U,Z,fun _ _ common start => reference u fit atM first.1 common start obs raw only ok⟩

theorem onPosting (s : AllSources u fit t m) (same : Viability.PairedSame v t n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) :
    Cross.Due p n ↔
      ∃ call : Established u fit t m,
        let h := call.history.1.progress.readings m
        let first := call.history.1.progress.first
        ∃ q : Posting t, ∃ H Y Z, Reference u fit h first.1 same cold q H Y Z ∧
          Prefix.Shared u fit h first.1 cold n p q H Y := by
  obtain ⟨call,each⟩ := s
  have progress := call.history.1.progress
  rw [Cross.due_iff same (progress.readings m).cold progress.first.1 p]
  constructor
  · rintro ⟨q,kept⟩
    obtain ⟨H,Y,Z,one⟩ := each q
    have result := one v n same cold
    exact ⟨call,q,H,Y,Z,result,(result.posting p).mp kept⟩
  rintro ⟨_,q,_,_,_,result,linked⟩
  exact ⟨q,(result.posting p).mpr linked⟩

/-- A zero-queue corollary on this call. EmptyQueues includes the
per-ticket EmptyLine for either source even if all inspections miss.
When both channels are empty at one reader, every mapped position is
protected, including for comparisons with additional notifications. -/
theorem zeroQueues {Z : Execution ev0 Nat}
    (ref : Reference u fit h done same cold q H Y Z) :
    EmptyQueues t m ∧ ∀ d r, (∀ c, (B.slice c).rows d r = 0) →
      (∀ s a f, Lookup.answer (z0).observers d r s a f = none) ∧
      ∀ J k j f,
        Frame.Protected (maskP (Receipt.code P0 J) (Receipt.cut cal0 J k))
          (.inl (.inl (((z0).source.m d).addr (.output r j f)))) := by
  refine ⟨emptyQueues (atCut h.cold done),?_⟩
  intro d r zero
  refine ⟨noAnswers z0 d r zero,?_⟩
  intro J k j f
  apply (ref.frame J k d r j f).2.2.1
  rw [←hits_eq,zero,zero]
  exact Nat.zero_le _

#assert_proof_axioms zeroQueues
#assert_proof_axioms reference
#assert_proof_axioms allSources_iff
#assert_proof_axioms onPosting
#print axioms onPosting
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
