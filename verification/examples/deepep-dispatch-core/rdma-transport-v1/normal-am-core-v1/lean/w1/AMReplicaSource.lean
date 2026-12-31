import AMReplicas

/-! For an ignored twin the actual source can be any chronologically
earlier writer of its cell. Every other active read remains fixed, the
entire coherence relation remains fixed and every cut stays valid. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program execution prior)
open _root_.W2.Stream (Event Posting byCut)
open _root_.W2.Open (Intervals)
open WriterOrder (eligible)
set_option maxRecDepth 65536
set_option maxHeartbeats 17000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {R : E → E → Prop} {X : Execution E Nat} {r w : E}

theorem earlierOnly (span : Intervals s) (ok : Consistent (ordered (program s) R) X)
    (back : ∀ i j, localOrder (program s) i j → s.access j = .write → X.cause i j)
    (rd : s.access r = .read) : eligible s r (X.readsFrom r) := by
  have h := span.spans r rd
  have wr := ok.rfIsWrite (r := r) rd
  have same := ok.rfSameAddress (r := r) rd
  refine ⟨wr,same,?_⟩
  rcases h.separated _ wr same with hit | early | late
  · rw [hit]
    exact h.supply
  · exact EveningC.SerialCut.trans early h.supply
  have after := back r (X.readsFrom r) ⟨late,same.symm,.inr ⟨rd,wr⟩⟩ wr
  exact (ok.noFutureSource rd after rfl).elim

theorem earlierTime (past : ∀ i, s.access i = .read → eligible s i (X.readsFrom i)) :
    Timely s X := by
  intro i rd
  have lt := (past i rd).2.2
  unfold prior EveningC.SerialCut.lt at lt
  unfold stamp
  omega

theorem fixedOrder (span : Intervals s) (ok : Consistent (ordered (program s) R) X)
    (back : ∀ i j, localOrder (program s) i j → s.access j = .write → X.cause i j) :
    X.coherence = (execution s).coherence := by
  have force (i j) (h : (execution s).coherence i j) : X.coherence i j :=
    ok.causalWritesCoherent h.1 h.2.1 h.2.2.1
      (back i j ⟨h.2.2.2,h.2.2.1,.inl ⟨h.1,.inr h.2.1⟩⟩ h.2.1)
  funext i j
  apply propext
  refine ⟨?_,force i j⟩
  intro edge
  obtain ⟨wi,wj,eq⟩ := ok.coherenceTyped edge
  have ne : i ≠ j := by rintro rfl; exact ok.coherenceIrrefl _ edge
  rcases span.ordered i j wi wj eq ne with good | bad
  · exact ⟨wi,wj,eq,good⟩
  exact (ok.coherenceIrrefl i (ok.coherenceTrans edge (force j i ⟨wj,wi,eq.symm,bad⟩))).elim

theorem sourceChoice (span : Intervals s) (sub : ∀ i j, R i j → prior s i j)
    (rd : s.access r = .read) (none : ∀ z, ¬ Chain R z r) (hit : eligible s r w) :
    ∃ Y, FixedOrders (least s R) Y ∧ Others (least s R) Y r ∧
      Consistent (ordered (program s) R) Y ∧ Y.readsFrom r = w ∧ Y.readValue r = s.value w := by
  apply (choice_iff (r := r) (w := w) (Deps.anyLeast span sub) rd).mp
  refine ⟨hit.1,hit.2.1,fun rel => False.elim rel,?_,fun z _ => none z⟩
  intro future
  exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans hit.2.2 (Chain.clock future sub))
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {r c : Event p} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "dropR" => absentSource u cold p

structure ReplicaRun (r : Event p) (Y : Execution (Event p) Nat) : Prop where
  valid : Consistent (ordered (program sch) (dropR r)) Y
  results : Results u cold p (dropR r) Y
  outputs : Tables u cold Y
  allOther : ∀ z, (sch).access z = .read → z ≠ r → Observes sch Y z
  source : eligible sch r (Y.readsFrom r)
  coherence : Y.coherence = (execution sch).coherence
  timely : Timely sch Y
  cuts : ∀ k, Consistent (maskP (ordered (program sch) (dropR r)) (byCut sch k))
    (maskX Y (byCut sch k))
  clock : FamilyAt u cold (dropR r) Y ↔ NoBack sch Y

theorem replicaRun (rd : (sch).access r = .read) (unused : ¬ Used p r)
    (same : Alike sch r c) (ne : c ≠ r) (ok : Consistent (ordered (program sch) (dropR r)) X) :
    ReplicaRun u cold p r X := by
  have span := _root_.W2.Stream.spans u.bytes cold p
  have rest := othersReach u cold p same ne
  have back : ∀ i j, localOrder (program sch) i j → (sch).access j = .write → X.cause i j :=
    fun i j edge wr => (rest i j edge (notWriter rd wr)).causal ok
  have time : Timely sch X := earlierTime (fun _ read => earlierOnly span ok back read)
  refine ⟨ok,ignoreTwin u cold p rd unused same ne _ ok,tables u cold ok,
    fun _ read miss => guardedRead span ok read (otherGuard span rd rest read miss),
    earlierOnly span ok back rd,fixedOrder span ok back,time,(valid_iff ok (s := sch) rfl).mpr time,?_⟩
  exact (calendar ok (s := sch) rfl).trans ⟨And.right,fun h => ⟨time,h⟩⟩

theorem replica_iff (rd : (sch).access r = .read) (unused : ¬ Used p r)
    (same : Alike sch r c) (ne : c ≠ r) (w : Event p) :
    eligible sch r w ↔
      ∃ Y, ReplicaRun u cold p r Y ∧ FamilyAt u cold (dropR r) Y ∧
        FixedOrders (least sch (dropR r)) Y ∧ Others (least sch (dropR r)) Y r ∧
        Y.readsFrom r = w ∧ Y.readValue r = (sch).value w := by
  constructor
  · intro hit
    have time := Deps.chronological u cold p (absentSub u cold p r)
    obtain ⟨Y,orders,others,ok,source,value⟩ :=
      sourceChoice (_root_.W2.Stream.spans u.bytes cold p) time rd (noIncoming u cold p rd) hit
    have run := replicaRun u cold p rd unused same ne ok
    have past : NoBack sch Y := by
      unfold NoBack
      rw [orders.1]
      exact least_time time
    exact ⟨Y,run,run.clock.mpr past,orders,others,source,value⟩
  rintro ⟨Y,run,_,_,_,eq,_⟩
  rw [← eq]
  exact run.source

#assert_proof_axioms earlierOnly
#assert_proof_axioms earlierTime
#assert_proof_axioms fixedOrder
#assert_proof_axioms sourceChoice
#assert_proof_axioms replicaRun
#assert_proof_axioms replica_iff
#print axioms replica_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
