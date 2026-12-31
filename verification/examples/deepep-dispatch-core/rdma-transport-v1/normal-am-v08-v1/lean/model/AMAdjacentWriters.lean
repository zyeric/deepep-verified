import AMSameData

/-! Reduce comparison of all same-cell writers to comparison of
consecutive generations. Each path between consecutive writers in
the local order starts either directly or through a reader between
the two writes. All such readers have the same designated source. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {R : E → E → Prop} {i j r : E}

structure NextWriter (s : EveningC.SerialCut.Schedule E A) (i j : E) : Prop where
  first : s.access i = .write
  last : s.access j = .write
  same : s.addr i = s.addr j
  time : prior s i j
  adjacent : ¬ ∃ k, Inside (program s) i j k

structure MidRead (s : EveningC.SerialCut.Schedule E A) (i j r : E) : Prop where
  read : s.access r = .read
  same : s.addr i = s.addr r
  early : prior s i r
  late : prior s r j

def HasEarlier (s : EveningC.SerialCut.Schedule E A) (i : E) :=
  ∃ w, s.access w = .write ∧ s.addr w = s.addr i ∧ prior s w i

structure FirstGap (s : EveningC.SerialCut.Schedule E A) (U : E → Prop) (i j : E) : Prop where
  pair : NextWriter s i j
  initial : ¬ HasEarlier s i
  someRead : ∃ r, MidRead s i j r
  unused : ∀ r, MidRead s i j r → ¬ U r

def Repair (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) (i j : E) :=
  R i j ∨ ∃ r, MidRead s i j r ∧ R i r

theorem nextWriter_iff (rank : Ranked (program s)) :
    OrderedWrites s R ↔ ∀ i j, NextWriter s i j → Chain R i j := by
  refine ⟨fun ww i j h => ww i j h.first h.last h.same h.time,?_⟩
  intro next0
  obtain ⟨gen,inc,_⟩ := rank
  have divide (n : Nat) : ∀ a b, s.access a = .write → s.access b = .write →
      s.addr a = s.addr b → prior s a b → gen b - gen a ≤ n → Chain R a b := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b wa wb same time width
      by_cases mid : ∃ z, Inside (program s) a b z
      · obtain ⟨z,wz,eq,left,right⟩ := mid
        have lo := inc a z wa wz eq left
        have hi := inc z b wz wb (eq.symm.trans same) right
        exact .join (ih (gen z - gen a) (by omega) a z wa wz eq left (Nat.le_refl _))
          (ih (gen b - gen z) (by omega) z b wz wb (eq.symm.trans same) right (Nat.le_refl _))
      exact next0 a b ⟨wa,wb,same,time,mid⟩
  exact fun a b wa wb eq time => divide _ a b wa wb eq time (Nat.le_refl _)

theorem NextWriter.incoming (h : NextWriter s i j) (m : MidRead s i j r) :
    basis (program s) i r := by
  apply (basis_to_read (P := program s) (i := i) (j := r) m.read).mpr
  refine ⟨h.first,m.same,m.early,?_⟩
  rintro ⟨k,wr,eq,early,late⟩
  exact h.adjacent ⟨k,wr,eq,early,EveningC.SerialCut.trans late m.late⟩

theorem NextWriter.outgoing (h : NextWriter s i j) (m : MidRead s i j r) :
    basis (program s) r j := by
  apply (basis_from_read (P := program s) (i := r) (j := j) m.read).mpr
  refine ⟨h.last,m.same.symm.trans h.same,m.late,?_⟩
  rintro ⟨k,wr,eq,early,late⟩
  exact h.adjacent ⟨k,wr,m.same.trans eq,EveningC.SerialCut.trans m.early early,late⟩

theorem NextWriter.bare (h : NextWriter s i j) (empty : ¬ ∃ r, MidRead s i j r) :
    basis (program s) i j := by
  apply (basis_writes (P := program s) (i := i) (j := j) h.first h.last).mpr
  refine ⟨h.same,h.time,?_⟩
  rintro ⟨k,(rd|wr),eq,early,late⟩
  · exact empty ⟨k,rd,eq,early,late⟩
  exact h.adjacent ⟨k,wr,eq,early,late⟩

theorem NextWriter.older (h : NextWriter s i j) (span : Intervals s) (m : MidRead s i j r) :
    (∃ w, Older s r w) ↔ HasEarlier s i := by
  have eq := (basis_source span m.read).mp (h.incoming m)
  constructor
  · rintro ⟨w,wr,loc,time⟩
    rw [← eq] at time
    exact ⟨w,wr,loc.trans m.same.symm,time⟩
  rintro ⟨w,wr,loc,time⟩
  rw [eq] at time
  exact ⟨w,wr,loc.trans m.same,time⟩

theorem NextWriter.repair (h : NextWriter s i j)
    (sub : ∀ a b, R a b → localOrder (program s) a b) (path : Chain R i j) :
    Repair s R i j := by
  rcases path.head with edge|⟨z,edge,tail⟩
  · exact .inl edge
  have left := sub i z edge
  have right := tail.bounds (Clocked.serial s) sub
  have ty : s.access z = .read ∨ s.access z = .write :=
    left.2.2.elim And.right (fun d => .inr d.2)
  rcases ty with rd|wr
  · exact .inr ⟨z,⟨rd,left.2.1,left.1,right.1⟩,edge⟩
  exact (h.adjacent ⟨z,wr,left.2.1,left.1,right.1⟩).elim

#assert_proof_axioms nextWriter_iff
#assert_proof_axioms NextWriter.incoming
#assert_proof_axioms NextWriter.outgoing
#assert_proof_axioms NextWriter.bare
#assert_proof_axioms NextWriter.older
#assert_proof_axioms NextWriter.repair
#print axioms nextWriter_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
