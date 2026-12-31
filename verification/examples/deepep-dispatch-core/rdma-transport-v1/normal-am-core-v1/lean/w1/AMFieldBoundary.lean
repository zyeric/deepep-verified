import AMReadGuard
import AMFieldFaithful
import AMAdjacent

/-! No hypothesis that R contains any basis edge. Results alone require
three path tests per used read, plus the served dependencies. Requiring
also all actual reads with source causes and the canonical coherence
forces precisely the local basis. The latter condition is equivalent
to the existing LocalRun interface under universal quantification. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program prior execution)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def ResultOrder (R : Event p → Event p → Prop) :=
  (∀ r, Used p r → ReadGuard sch R r) ∧ (∀ i j, ServedEdge p i j → R i j)

theorem pathResults (sub : ∀ i j, R i j → prior sch i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Results u cold p R Y) ↔
      (∀ r, Used p r → ReadGuard sch R r) ∧
      (∀ i j, ServedEdge p i j → Chain R i j) := by
  have span := _root_.W2.Stream.spans u.bytes cold p
  constructor
  · intro all
    refine ⟨?_,selectedEdges u cold p (all _ (Deps.anyLeast span sub))⟩
    intro r used
    apply (read_iff span (trace_ranked u.bytes cold p) sub (usedRead u cold p used)).mp
    exact fun _ ok => selectedReads u cold p (all _ ok) r used
  rintro ⟨reads,edges⟩ Y ok
  exact fromObservations u cold p ok
    (fun r used => guardedRead span ok (usedRead u cold p used) (reads r used))
    (fun i j d => (edges i j d).causal ok)

theorem universalResults (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Results u cold p R Y) ↔
      ResultOrder u cold p R := by
  rw [pathResults u cold p (Deps.chronological u cold p sub)]
  constructor
  · rintro ⟨reads,edges⟩
    exact ⟨reads,fun i j d =>
      Deps.essential_direct u cold p (required u cold p (.inr d.1)) R sub (edges i j d)⟩
  exact fun h => ⟨h.1,fun i j d => .edge (h.2 i j d)⟩

theorem localBasis (sub : ∀ i j, R i j → flow u cold p i j)
    (all : ∀ Y, Consistent (ordered (program sch) R) Y →
      (∀ r, (sch).access r = .read → Observes sch Y r) ∧
        Y.coherence = (execution sch).coherence) :
    ∀ i j, basis (program sch) i j → R i j := by
  have span := _root_.W2.Stream.spans u.bytes cold p
  have rank := trace_ranked u.bytes cold p
  have time := Deps.chronological u cold p sub
  have readLaw (r) (rd : (sch).access r = .read) : ReadGuard sch R r :=
    (read_iff span rank time rd).mp (fun Y ok => (all Y ok).1 r rd)
  intro i j h
  apply Deps.localDirect u cold p h R sub
  rcases h.1.2.2 with ⟨wi,rj|wj⟩ | ⟨ri,wj⟩
  · have id := (basis_source span rj).mp h
    rw [id]
    exact (readLaw j rj).source
  · apply (WriterOrder.coherence_iff span rank time wi wj h.1.2.1).mp
    intro Y ok
    rw [(all Y ok).2]
    exact ⟨wi,wj,h.1.2.1,h.1.1⟩
  exact (readLaw i ri).newer j wj h.1.2.1.symm h.1.1

theorem exactLocal (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → LocalRun u cold R Y) ↔
      ∀ i j, basis (program sch) i j → R i j := by
  constructor
  · intro all
    apply localBasis u cold p sub
    intro Y ok
    have run := all Y ok
    exact ⟨fun r rd => ⟨(run.reads r rd).source,(run.reads r rd).earlier⟩,run.coherence⟩
  intro keep Y ok
  exact runOf u cold ok (basis_cause (Clocked.serial sch) (trace_ranked u.bytes cold p) keep ok)

theorem localResults_iff (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y →
      LocalRun u cold R Y ∧ Results u cold p R Y) ↔
    ∀ i j, servedSteps u cold p i j → R i j := by
  constructor
  · intro all
    have keys := (exactLocal u cold p sub).mp (fun Y ok => (all Y ok).1)
    have tests := (universalResults u cold p sub).mp (fun Y ok => (all Y ok).2)
    exact fun i j h => h.elim (keys i j) (tests.2 i j)
  intro keep Y ok
  have out := (faithful_iff u cold p sub).mpr keep Y ok
  exact ⟨out.full,out.results⟩

theorem complete_iff {m : Nat} (done : v.Finished m)
    (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y →
      LocalRun u cold R Y ∧ Results u cold p R Y) ↔
    ∀ i j, steps u cold p i j → R i j := by
  have eq := (served_eq u cold p).mpr (fun i => by
    obtain ⟨q,hit,_⟩ := Deps.servedAt cold done i
    exact ⟨q,hit⟩)
  rw [← eq]
  exact localResults_iff u cold p sub

#assert_proof_axioms pathResults
#assert_proof_axioms universalResults
#assert_proof_axioms localBasis
#assert_proof_axioms exactLocal
#assert_proof_axioms localResults_iff
#assert_proof_axioms complete_iff
#print axioms universalResults
#print axioms localResults_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
