import MNFixed
import MNUnposted

/-! Two distinct uses of the same result: extend a given finite
prefix with an admissible posting, or finish the supplied infinite
trace itself. Both results include Reference.realizedAt for the
same timeline and cut family. No future completion is an argument
to either test. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000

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

theorem outcome_iff : AllSources u fit v m ↔ Outcome u fit v m :=
  (allSources_iff u fit).trans (fixed_iff u fit)

theorem exactCall (cold : v.state 0 = Pair.initial B) :
    Inputs v ↔ ∃ m, AllSources u fit v m ∧ ∀ j, AllSources u fit v j → j = m := by
  rw [actual_iff u fit cold]
  constructor
  · rintro ⟨m,call,only⟩
    exact ⟨m,(allSources_iff u fit).mpr call,
      fun j other => only j ((allSources_iff u fit).mp other)⟩
  rintro ⟨m,call,only⟩
  exact ⟨m,(allSources_iff u fit).mp call,
    fun j other => only j ((allSources_iff u fit).mpr other)⟩

theorem usingStream (cold : v.state 0 = Pair.initial B) (s : Poll.Stream v X) :
    (Transit.Scheduled v ∧ (∃ f, Poll.Frontier v X f) ∧ ∀ n, Ballot.Covered v n) ↔
      ∃ m, AllSources u fit v m ∧ ∀ j, AllSources u fit v j → j = m := by
  rw [← exactCall u fit cold]
  constructor
  · rintro ⟨service,⟨_,front⟩,votes⟩
    exact fromPolling cold service s front votes
  intro raw
  obtain ⟨m,call,_⟩ := (actual_iff u fit cold).mp raw
  exact (pollingCriterion u fit cold s).mpr ⟨m,withPolling u fit s call⟩

/-- A stream with either no inputs or no selected rows needs the
same service assumptions. On the original trajectory the empty
queues are accounted for at the same first completion. -/
theorem emptyFromStream (cold : v.state 0 = Pair.initial B) (s : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ f, Poll.Frontier v X f)
    (votes : ∀ n, Ballot.Covered v n) :
    ∃ m, AllSources u fit v m ∧ (∀ j, AllSources u fit v j → j = m) ∧
      EmptyQueues v m ∧ ∃ call : Established u fit v m,
        let h := call.history.1.progress.readings m
        let first := call.history.1.progress.first
        ∀ q : Posting v, ∃ H Y Z, ∀ n, ∀ same : Viability.PairedSame v v n,
          Reference u fit h first.1 same cold q H Y Z ∧
            ∀ d r, (∀ c, (B.slice c).rows d r = 0) →
              ∀ s a f, Lookup.answer (W2.Rise.model u fit h first.1).observers d r s a f = none := by
  obtain ⟨m,all,unique⟩ := (usingStream u fit cold s).mp ⟨service,front,votes⟩
  refine ⟨m,all,unique,?_⟩
  obtain ⟨call,each⟩ := all
  have first := call.history.1.progress.first
  refine ⟨emptyQueues (atCut cold first.1),call,?_⟩
  intro h first0 post
  obtain ⟨J,U,Z,one⟩ := each post
  refine ⟨J,U,Z,?_⟩
  intro n both
  have ref := one v n both cold
  exact ⟨ref,fun d r zero => ((zeroQueues u fit h first0.1 ref).2 d r zero).1⟩

theorem finite (cold : v.state 0 = Pair.initial B) (n : Nat) :
    ReadInputs v n ↔ ∃ t m, Viability.PairedSame v t n ∧ AllSources u fit t m := by
  rw [finite_iff u fit cold n]
  exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (allSources_iff u fit).symm

theorem step (cold : v.state 0 = Pair.initial B) (n : Nat) (c : D) :
    ReadInputs v n ∧ Unfinished v n c ↔
      ∃ t m, Move v t n c ∧ n < m ∧ AllSources u fit t m := by
  rw [step_iff u fit cold n c]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (allSources_iff u fit).symm)

def KeepsInput (cold : v.state 0 = Pair.initial B) (n : Nat) (p : Posting v) :=
  ∃ t m, ∃ same : Viability.PairedSame v t n, ∃ call : Established u fit t m,
    let h := call.history.1.progress.readings m
    let first := call.history.1.progress.first
    ∃ q : Posting t, ∃ H Y Z, Reference u fit h first.1 same cold q H Y Z ∧
      Prefix.Shared u fit h first.1 cold n p q H Y

theorem givenPosting (cold : v.state 0 = Pair.initial B) (n : Nat) (p : Posting v) :
    ReadInputs v n ∧ Cross.Due p n ↔ KeepsInput u fit cold n p := by
  constructor
  · rintro ⟨raw,due⟩
    obtain ⟨t,m,same,all⟩ := (finite u fit cold n).mp raw
    exact ⟨t,m,same,(onPosting u fit all same cold p).mp due⟩
  rintro ⟨t,m,same,call,rest⟩
  have all := (allSources_iff u fit).mpr call
  exact ⟨(finite u fit cold n).mpr ⟨t,m,same,all⟩,
    (onPosting u fit all same cold p).mpr ⟨call,rest⟩⟩

theorem stopsHere {p : Posting v} (sep : Prefix.Separation v n p) :
    ¬ KeepsInput u fit sep.cold n p ∧
      KeepsInput u fit sep.cold n (Posting.atWait v) := by
  refine ⟨?_,(givenPosting u fit sep.cold n _).mp ⟨sep.safe,Cross.Due.mode .waited _ _⟩⟩
  intro yes
  obtain ⟨i,k,wait,early,miss⟩ := sep.wait
  exact miss (((givenPosting u fit sep.cold n p).mpr yes).2 i k wait early).1

theorem endToEnd : CallResult u (AllSources u) ∧
    ∀ cap : Within B, ∀ v : Pair.Trace B, ∀ cold : v.state 0 = Pair.initial B,
      (Inputs v ↔ ∃ m, AllSources u cap.fits v m ∧
        ∀ j, AllSources u cap.fits v j → j = m) ∧
      (∀ X, Poll.Stream v X →
        ((Transit.Scheduled v ∧ (∃ f, Poll.Frontier v X f) ∧ ∀ n, Ballot.Covered v n) ↔
          ∃ m, AllSources u cap.fits v m ∧ ∀ j, AllSources u cap.fits v j → j = m)) ∧
      (∀ n, ReadInputs v n ↔ ∃ t m, Viability.PairedSame v t n ∧ AllSources u cap.fits t m) ∧
      (∀ n p, ReadInputs v n ∧ Cross.Due p n ↔ KeepsInput u cap.fits cold n p) ∧
      ∀ n c, ReadInputs v n ∧ Unfinished v n c ↔
        ∃ t m, Move v t n c ∧ n < m ∧ AllSources u cap.fits t m :=
  ⟨withEvidence u (AllSources u) (fun lim _ _ => outcome_iff u lim),
    fun cap _ start => ⟨exactCall u cap.fits start,fun _ => usingStream u cap.fits start,
      finite u cap.fits start,givenPosting u cap.fits start,step u cap.fits start⟩⟩

#assert_proof_axioms outcome_iff
#assert_proof_axioms exactCall
#assert_proof_axioms usingStream
#assert_proof_axioms emptyFromStream
#assert_proof_axioms finite
#assert_proof_axioms step
#assert_proof_axioms givenPosting
#assert_proof_axioms stopsHere
#assert_proof_axioms endToEnd
#print axioms endToEnd
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
