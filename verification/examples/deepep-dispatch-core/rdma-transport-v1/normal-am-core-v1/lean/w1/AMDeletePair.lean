import AMCutEdge

/-! For two successive reads of generations occupying one cell, remove
one conflict at a time. The forward mistake violates RF closure between
the read and the next store. The stale mistake can retain every cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
open EveningC.SerialCut (Schedule program execution prior trans)
open _root_.W2.Stream (active byCut date)
set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

variable {E A : Type}

structure Consecutive (s : EveningC.SerialCut.Schedule E A) (i j : E) : Prop where
  first : s.access i = .read
  second : s.access j = .read
  alias : s.addr i = s.addr j
  step : prior s i (s.fromWrite j)
  next : Adjacent s i (s.fromWrite j)
  supply : Adjacent s (s.fromWrite j) j

variable {s : EveningC.SerialCut.Schedule E A} {i j : E}

theorem Consecutive.distinct (pair : Consecutive s i j) (span : _root_.W2.Open.Intervals s) :
    s.fromWrite i ≠ s.fromWrite j := by
  have order : prior s (s.fromWrite i) (s.fromWrite j) :=
    trans (span.spans _ pair.first).supply pair.step
  intro eq
  rw [eq] at order
  exact span.consistent.causeIrrefl _ order

theorem Consecutive.future (pair : Consecutive s i j) (span : _root_.W2.Open.Intervals s) :
    Changed s i (s.fromWrite j) i (s.fromWrite i) (s.fromWrite j)
      (replace s i (s.fromWrite j) i (s.fromWrite j)) := by
  have fresh := span.spans _ pair.second
  have loc := fresh.alias.trans pair.alias.symm
  refine changed span ⟨pair.step,loc.symm,.inr ⟨pair.first,fresh.writer⟩⟩
    pair.next pair.first rfl (pair.distinct span).symm ?_
  refine ⟨fresh.writer,loc,fun h => False.elim h,fun e => e.2 rfl rfl,?_⟩
  intro z co e
  exact span.consistent.causeIrrefl i (trans pair.step (trans co.2.2.2 e.1.1))

theorem Consecutive.stale (pair : Consecutive s i j) (span : _root_.W2.Open.Intervals s) :
    Changed s (s.fromWrite j) j j (s.fromWrite j) (s.fromWrite i)
      (replace s (s.fromWrite j) j j (s.fromWrite i)) := by
  have old := span.spans _ pair.first
  have fresh := span.spans _ pair.second
  have before : prior s (s.fromWrite i) j :=
    trans old.supply (trans pair.step fresh.supply)
  refine changed span ⟨fresh.supply,fresh.alias,.inl ⟨fresh.writer,.inl pair.second⟩⟩
    pair.supply pair.second rfl (pair.distinct span) ?_
  refine ⟨old.writer,old.alias.trans pair.alias,fun h => False.elim h,
    fun e => span.consistent.causeIrrefl j (trans e.1.1 before),?_⟩
  intro z co e
  have loc : s.addr z = s.addr i := co.2.2.1.symm.trans old.alias
  rcases old.separated z co.2.1 loc with hit|early|later
  · subst z
    exact span.consistent.coherenceIrrefl _ co
  · exact span.consistent.causeIrrefl z (trans early co.2.2.2)
  rcases fresh.separated z co.2.1 (loc.trans pair.alias) with hit|early|later'
  · exact e.2 hit rfl
  · exact pair.next z loc later early
  exact span.consistent.causeIrrefl j (trans later' e.1.1)

theorem Changed.atTimes {a b r old new : E} {Y : CommVerify.EventGraph.Execution E Nat}
    {t u : Nat} (change0 : Changed s a b r old new Y) (span : _root_.W2.Open.Intervals s)
    (seen : date s r t) (supplied : date s new u) (k : Nat) :
    ValidCut s a b Y k ↔ (t < k → u < k) := by
  have ref := _root_.W2.Stream.family span
  rw [change0.check k,ref.exactAt _ _ seen k,ref.exactAt _ _ supplied k]

#assert_proof_axioms Consecutive.distinct
#assert_proof_axioms Consecutive.future
#assert_proof_axioms Consecutive.stale
#assert_proof_axioms Changed.atTimes
#print axioms Consecutive.future
#print axioms Consecutive.stale
end Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
