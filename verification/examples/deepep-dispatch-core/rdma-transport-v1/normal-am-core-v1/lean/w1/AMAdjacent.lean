import AMBasis
import W2OpenLimit

/-! The local basis has only three shapes. In a schedule with intervals,
the sole incoming edge of a read comes from its own designated writer.
Outgoing edges from a read stop at the next writer. An adjacent write
pair has a direct edge only when no reader bridges the gap. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph
open EveningC.SerialCut (Schedule program)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {E A V : Type} {P : Program E A V} {i j : E}

theorem read_left (rd : P.access i = .read) (pair : localOrder P i j) :
    P.access j = .write := by
  rcases pair.2.2 with ⟨wr,_⟩ | ⟨_,wr⟩
  · rw [rd] at wr
    contradiction
  exact wr

theorem read_right (rd : P.access j = .read) (pair : localOrder P i j) :
    P.access i = .write := by
  rcases pair.2.2 with ⟨wr,_⟩ | ⟨_,wr⟩
  · exact wr
  rw [rd] at wr
  contradiction

theorem basis_to_read (rd : P.access j = .read) :
    basis P i j ↔ P.access i = .write ∧ P.address i = P.address j ∧
      P.programOrder i j ∧ ¬ ∃ w, Inside P i j w := by
  constructor
  · intro h
    have wr := read_right rd h.1
    refine ⟨wr,h.1.2.1,h.1.1,?_⟩
    rintro ⟨w,ww,eq,first,last⟩
    exact h.2 ⟨w,⟨first,eq,.inl ⟨wr,.inr ww⟩⟩,
      last,eq.symm.trans h.1.2.1,.inl ⟨ww,.inl rd⟩⟩
  rintro ⟨wr,eq,po,no⟩
  refine ⟨⟨po,eq,.inl ⟨wr,.inl rd⟩⟩,?_⟩
  rintro ⟨w,left,right⟩
  exact no ⟨w,read_right rd right,left.2.1,left.1,right.1⟩

theorem basis_from_read (rd : P.access i = .read) :
    basis P i j ↔ P.access j = .write ∧ P.address i = P.address j ∧
      P.programOrder i j ∧ ¬ ∃ w, Inside P i j w := by
  constructor
  · intro h
    have wr := read_left rd h.1
    refine ⟨wr,h.1.2.1,h.1.1,?_⟩
    rintro ⟨w,ww,eq,first,last⟩
    exact h.2 ⟨w,⟨first,eq,.inr ⟨rd,ww⟩⟩,
      last,eq.symm.trans h.1.2.1,.inl ⟨ww,.inr wr⟩⟩
  rintro ⟨wr,eq,po,no⟩
  refine ⟨⟨po,eq,.inr ⟨rd,wr⟩⟩,?_⟩
  rintro ⟨w,left,right⟩
  exact no ⟨w,read_left rd left,left.2.1,left.1,right.1⟩

theorem basis_writes (wi : P.access i = .write) (wj : P.access j = .write) :
    basis P i j ↔ P.address i = P.address j ∧ P.programOrder i j ∧
      ¬ ∃ k, (P.access k = .read ∨ P.access k = .write) ∧ P.address i = P.address k ∧
        P.programOrder i k ∧ P.programOrder k j := by
  constructor
  · intro h
    refine ⟨h.1.2.1,h.1.1,?_⟩
    rintro ⟨k,what,eq,left,right⟩
    apply h.2
    refine ⟨k,⟨left,eq,.inl ⟨wi,what⟩⟩,right,eq.symm.trans h.1.2.1,?_⟩
    rcases what with rd | wr
    · exact .inr ⟨rd,wj⟩
    exact .inl ⟨wr,.inr wj⟩
  rintro ⟨eq,po,no⟩
  refine ⟨⟨po,eq,.inl ⟨wi,.inr wj⟩⟩,?_⟩
  rintro ⟨k,left,right⟩
  have access : P.access k = .read ∨ P.access k = .write :=
    left.2.2.elim And.right (fun h => .inr h.2)
  exact no ⟨k,access,left.2.1,left.1,right.1⟩

theorem basis_source {s : Schedule E A} (ints : Intervals s) (rd : s.access j = .read) :
    basis (program s) i j ↔ i = s.fromWrite j := by
  rw [basis_to_read (P := program s) (j := j) rd]
  have q := ints.spans j rd
  constructor
  · rintro ⟨wi,eq,past,no⟩
    rcases q.separated i wi eq with same | older | future
    · exact same
    · exact (no ⟨s.fromWrite j,q.writer,eq.trans q.alias.symm,older,q.supply⟩).elim
    exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans past future)).elim
  intro same
  subst i
  refine ⟨q.writer,q.alias,q.supply,?_⟩
  rintro ⟨w,wr,eq,past,later⟩
  rcases q.separated w wr (eq.symm.trans q.alias) with same | older | future
  · subst w
    exact EveningC.SerialCut.irrefl _ past
  · exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans past older)
  exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans later future)

#assert_proof_axioms read_left
#assert_proof_axioms read_right
#assert_proof_axioms basis_to_read
#assert_proof_axioms basis_from_read
#assert_proof_axioms basis_writes
#assert_proof_axioms basis_source
#print axioms basis_source
end Q1.Progress.Output.Dispatch.Late.Night.AM
