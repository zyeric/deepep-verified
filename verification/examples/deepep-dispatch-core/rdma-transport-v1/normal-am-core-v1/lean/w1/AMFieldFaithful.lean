import AMResultsOnly
import AMFlexible

/-! One projection preserves every active read and its source cause,
the exact conflict directions and coherence, and results of completed
tickets. No retention hypothesis on local basis edges is assumed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program execution prior)
open _root_.W2.Stream (Event Posting byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A} {i j : E}
    {S : E → E → Prop} {Y : Execution E Nat}

theorem writeReadOrder (sp : _root_.W2.Open.Intervals s) (wr : s.access i = .write)
    (rd : s.access j = .read) (same : s.addr i = s.addr j) :
    prior s i j ∨ prior s j i := by
  have h := sp.spans j rd
  rcases h.separated i wr same with eq|early|late
  · rw [eq]
    exact .inl h.supply
  · exact .inl (EveningC.SerialCut.trans early h.supply)
  exact .inr late

theorem conflictExact (sp : _root_.W2.Open.Intervals s)
    (ok : Consistent (ordered (program s) S) Y) (cover : Covers (program s) Y.cause)
    (con : conflict (program s) i j) : Y.cause i j ↔ prior s i j := by
  refine ⟨?_,fun time => cover i j ⟨time,con⟩⟩
  intro edge
  have ne : i ≠ j := by rintro rfl; exact ok.causeIrrefl _ edge
  have split : prior s i j ∨ localOrder (program s) j i := by
    rcases con with ⟨same,(⟨wi,rj|wj⟩|⟨ri,wj⟩)⟩
    · exact (writeReadOrder sp wi rj same).elim Or.inl
        (fun t => .inr ⟨t,same.symm,.inr ⟨rj,wi⟩⟩)
    · exact (sp.ordered i j wi wj same ne).elim Or.inl
        (fun t => .inr ⟨t,same.symm,.inl ⟨wj,.inr wi⟩⟩)
    exact (writeReadOrder sp wj ri same.symm).elim
      (fun t => .inr ⟨t,same.symm,.inl ⟨wj,.inl ri⟩⟩) Or.inl
  rcases split with good | bad
  · exact good
  exact (ok.causeIrrefl i (ok.causeTrans edge (cover j i bad))).elim

theorem fromBasisCause (rank : Ranked (program s)) (ok : Consistent (ordered (program s) S) Y)
    (force : ∀ a b, basis (program s) a b → Y.cause a b) : Covers (program s) Y.cause := by
  intro a b edge
  have chain := basis_closes (Clocked.serial s) rank a b edge
  clear edge
  induction chain with
  | edge h => exact force _ _ h
  | join _ _ left right => exact ok.causeTrans left right
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

structure Faithful (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop where
  full : LocalRun u cold R X
  directions : ∀ i j, conflict (program sch) i j → (X.cause i j ↔ prior sch i j)
  results : Results u cold p R X

theorem observation_iff (ok : Consistent (ordered (program sch) R) X) :
    Faithful u cold p R X ↔ ∀ i j, servedSteps u cold p i j → X.cause i j := by
  constructor
  · rintro exact0 i j (key|d)
    · exact (exact0.directions i j key.1.2).mpr key.1.1
    exact selectedEdges u cold p exact0.results i j d
  intro force
  have cov := fromBasisCause (trace_ranked u.bytes cold p) ok (fun i j h => force i j (.inl h))
  have good := runOf u cold ok cov
  refine ⟨good,fun _ _ c => conflictExact (_root_.W2.Stream.spans u.bytes cold p) ok cov c,?_⟩
  apply fromObservations u cold p ok _ (fun i j d => force i j (.inr d))
  intro r used
  have rd := good.reads r (usedRead u cold p used)
  exact ⟨rd.source,rd.earlier⟩

theorem projectedCut (exact0 : Faithful u cold p R X) (k : Nat) :
    let L := byCut sch k
    let P := maskP (ordered (program sch) R) L
    let Y := maskX X L
    FixedReads P sch Y ∧ Y.coherence = (maskX (execution sch) L).coherence ∧
    ∀ i j, conflict P i j → (Y.cause i j ↔ (maskP (program sch) L).programOrder i j) := by
  refine ⟨maskReads exact0.full.reads (exact0.full.cuts k),?_,?_⟩
  · funext i j
    change (byCut sch k i ∧ byCut sch k j ∧ X.coherence i j) =
      (byCut sch k i ∧ byCut sch k j ∧ (execution sch).coherence i j)
    rw [exact0.full.coherence]
  intro i j pair
  have conflict0 : conflict (program sch) i j := by
    refine ⟨pair.1,?_⟩
    rcases pair.2 with ⟨wi,rj|wj⟩|⟨ri,wj⟩
    · exact .inl ⟨(_root_.W2.Mask.wr.mp wi).2,.inl (_root_.W2.Mask.rd.mp rj).2⟩
    · exact .inl ⟨(_root_.W2.Mask.wr.mp wi).2,.inr (_root_.W2.Mask.wr.mp wj).2⟩
    exact .inr ⟨(_root_.W2.Mask.rd.mp ri).2,(_root_.W2.Mask.wr.mp wj).2⟩
  exact and_congr Iff.rfl (and_congr Iff.rfl (exact0.directions i j conflict0))

theorem faithful_iff (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Faithful u cold p R Y) ↔
    ∀ i j, servedSteps u cold p i j → R i j := by
  constructor
  · intro all i j edge
    have ok := Deps.anyLeast (_root_.W2.Stream.spans u.bytes cold p)
      (Deps.chronological u cold p sub)
    have path := (observation_iff u cold p ok).mp (all _ ok) i j edge
    have key := required u cold p (servedSub u cold p i j edge)
    exact Deps.essential_direct u cold p key R sub path
  intro keep Y ok
  exact (observation_iff u cold p ok).mpr (fun i j h => ok.programOrderCausal (keep i j h))

theorem faithfulFinished {m : Nat} (done : v.Finished m)
    (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ Y, Consistent (ordered (program sch) R) Y → Faithful u cold p R Y) ↔
    ∀ i j, steps u cold p i j → R i j := by
  have eq := (served_eq u cold p).mpr (fun i => by
    obtain ⟨q,hit,_⟩ := Deps.servedAt cold done i
    exact ⟨q,hit⟩)
  rw [← eq]
  exact faithful_iff u cold p sub

#assert_proof_axioms writeReadOrder
#assert_proof_axioms conflictExact
#assert_proof_axioms fromBasisCause
#assert_proof_axioms observation_iff
#assert_proof_axioms projectedCut
#assert_proof_axioms faithful_iff
#assert_proof_axioms faithfulFinished
#print axioms faithful_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
