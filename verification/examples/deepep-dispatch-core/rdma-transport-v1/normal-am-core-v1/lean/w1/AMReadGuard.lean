import AMWriterWitness
import AMChoice

/-! Exact guarantee for one selected read. Its source must cause it.
Earlier writes must reach that source, and the read must reach later
writes. Each necessity proof uses a consistent execution, with no
assumption about a local basis being retained. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A} {R : E → E → Prop}
    {X : Execution E Nat} {r w : E}

structure ReadGuard (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) (r : E) : Prop where
  source : Chain R (s.fromWrite r) r
  older : ∀ w, s.access w = .write → s.addr w = s.addr r →
      prior s w (s.fromWrite r) → Chain R w (s.fromWrite r)
  newer : ∀ w, s.access w = .write → s.addr w = s.addr r →
      prior s r w → Chain R r w

theorem guardedRead (span : Intervals s) (ok : Consistent (ordered (program s) R) X)
    (rd : s.access r = .read) (g : ReadGuard s R r) : Observes s X r := by
  have h := span.spans r rd
  have source := g.source.causal ok
  refine ⟨ok.readsFromUnique rd source ?_,source⟩
  intro w wr eq
  rcases h.separated w wr eq with hit|before|after
  · exact .inl hit
  · exact .inr (.inl (ok.causalWritesCoherent wr h.writer (eq.trans h.alias.symm)
      ((g.older w wr eq before).causal ok)))
  exact .inr (.inr ((g.newer w wr eq after).causal ok))

theorem futureSource (span : Intervals s) (sub : ∀ i j, R i j → prior s i j)
    (rd : s.access r = .read) (wr : s.access w = .write)
    (eq : s.addr w = s.addr r) (after : prior s r w) (miss : ¬ Chain R r w) :
    ∃ Y, FixedOrders (least s R) Y ∧ Others (least s R) Y r ∧
      Consistent (ordered (program s) R) Y ∧ Y.readsFrom r = w ∧ Y.readValue r = s.value w := by
  have ok := Deps.anyLeast span sub
  have can : Candidate (ordered (program s) R) (least s R) r w := by
    refine ⟨wr,eq,fun rel => False.elim rel,miss,?_⟩
    intro z co edge
    exact EveningC.SerialCut.irrefl _
      (EveningC.SerialCut.trans after (EveningC.SerialCut.trans co.2.2.2 (Chain.clock edge sub)))
  exact (choice_iff (r := r) (w := w) ok rd).mp can

theorem read_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read) :
    (∀ X, Consistent (ordered (program s) R) X → Observes s X r) ↔ ReadGuard s R r := by
  refine ⟨?_,fun g _ ok => guardedRead span ok rd g⟩
  intro all
  have h := span.spans r rd
  refine ⟨(all _ (Deps.anyLeast span sub)).2,?_,?_⟩
  · intro w wr eq before
    have ne : w ≠ s.fromWrite r := by
      intro same
      rw [same] at before
      exact EveningC.SerialCut.irrefl _ before
    apply Classical.byContradiction
    intro miss
    obtain ⟨Y,ok,_,_,wrong⟩ :=
      WriterOrder.canReverse span rank sub wr h.writer (eq.trans h.alias.symm) ne miss
    exact wrong r rd ⟨wr,eq,EveningC.SerialCut.trans before h.supply⟩ (all Y ok).1
  intro w wr eq after
  apply Classical.byContradiction
  intro miss
  obtain ⟨Y,_,_,ok,src,_⟩ := futureSource span sub rd wr eq after miss
  have hit := (all Y ok).1.symm.trans src
  have early := h.supply
  rw [hit] at early
  exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans early after)

#assert_proof_axioms guardedRead
#assert_proof_axioms futureSource
#assert_proof_axioms read_iff
#print axioms read_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
