import ODReference

/-! Public original-trace customer. The only routing hypotheses are on
    the input. The service, polling and voting contract is exactly the one
    used by M for the trace supplied by the caller. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
open Q1.OccurrenceDelivery (Delivery Fits)
open Q1.OccurrenceDelivery.Model (batch layout actualRows UniqueOwners)
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat} {X : Execution Pulse.Node Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v m) (done : v.Finished m)
local notation "model0" => W2.Rise.model u fit h done

/-- The same receiver posting, graph, observation and execution persist
    across all compatible prefixes and all cuts after first completion. -/
structure OnPosting (X : Execution Pulse.Node Nat)
    (q : Posting v) (H : Checks q → (model0).source.g.E)
    (Y : Execution (Carrier model0 q) Nat) (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) :
    Prop where
  compatible : ∀ w : Pair.Trace B, ∀ n, ∀ same : Viability.PairedSame w v n,
    ∀ start : w.state 0 = Pair.initial B, Reference u fit h done same start q H Y Z
  connected : Connected X model0 q H Y
  reads : RoutedReads u fit h done q H Y X
  polling : Poll.Tape v m (Poll.part v X m)
  sampled : ∀ k, m ≤ k → referenceRows u fit h done q Z k = actualRows model0
  indexed : ∀ k, m ≤ k → ∀ r ∈ referenceRows u fit h done q Z k,
    Located u fit h done q H Y Z k r
  delivered : ∀ k, m ≤ k → Q1.OccurrenceDelivery.Delivery (batch u) (layout u) (referenceRows u fit h done q Z k)

/-- The call is chosen before the posting, and the cuts in OnPosting
    share that same call. No supposition about delivery is an input. -/
def Completed (v : Pair.Trace B) (X : Execution Pulse.Node Nat) (m : Nat) : Prop :=
  ∃ call : Established u fit v m,
    let live := call.history.1.progress.readings m
    let stop := call.history.1.progress.first.1
    Late.OutputAt (W2.Rise.model u fit live stop) ∧
    ∀ q : Posting v, ∃ H Y Z, OnPosting u fit live stop X q H Y Z

theorem completed_iff (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (mask : u.Routed) (small : Fits (layout u)) (part : UniqueOwners (batch u) (layout u)) :
    Completed u fit v X m ↔ AllSources u fit v m := by
  constructor
  · rintro ⟨call,_,post⟩
    refine ⟨call,?_⟩
    intro _ _ q
    obtain ⟨H,Y,Z,onPost⟩ := post q
    exact ⟨H,Y,Z,onPost.compatible⟩
  rintro ⟨call,post⟩
  let live := call.history.1.progress.readings m
  let stop := call.history.1.progress.first.1
  refine ⟨call,Late.output (W2.Rise.model u fit live stop),?_⟩
  intro q
  obtain ⟨H,Y,Z,refs⟩ := post q
  have ref := refs v m ⟨rfl,fun _ _ => rfl⟩ cold
  obtain ⟨connection,reads,tape⟩ := ref.stream X log
  exact ⟨H,Y,Z,refs,connection,reads,tape,fun _ le => rows_eq u fit live stop ref le,
    fun _ le => located u fit live stop ref le,
    fun _ le => deliveryAt u fit live stop ref le mask small part⟩

/-- Completion on the original trace with the exact service criterion.
    The reverse direction uses the M call, never the permutation alone. -/
theorem original_iff (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (mask : u.Routed) (small : Fits (layout u)) (part : UniqueOwners (batch u) (layout u)) :
    (Transit.Scheduled v ∧ (∃ g, Poll.Frontier v X g) ∧ ∀ n, Ballot.Covered v n) ↔
      ∃ m, Completed u fit v X m ∧ ∀ j, AllSources u fit v j → j = m := by
  rw [usingStream u fit cold log]
  constructor
  · rintro ⟨m,all,only⟩
    exact ⟨m,(completed_iff u fit cold log mask small part).mpr all,only⟩
  rintro ⟨m,result,only⟩
  exact ⟨m,(completed_iff u fit cold log mask small part).mp result,only⟩

/-- Use this entry point for a particular trace and stream. There is
    neither a trace existential nor a delivery premise on the left. -/
theorem run (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (service : Transit.Scheduled v) (front : ∃ g, Poll.Frontier v X g)
    (votes : ∀ n, Ballot.Covered v n) (mask : u.Routed) (small : Fits (layout u))
    (part : UniqueOwners (batch u) (layout u)) :
    ∃ m, Completed u fit v X m ∧ ∀ j, AllSources u fit v j → j = m :=
  (original_iff u fit cold log mask small part).mp ⟨service,front,votes⟩

#assert_proof_axioms completed_iff
#assert_proof_axioms original_iff
#assert_proof_axioms run
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
