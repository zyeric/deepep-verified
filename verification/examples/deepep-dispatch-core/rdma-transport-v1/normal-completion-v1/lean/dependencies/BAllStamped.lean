import BStamped
import BFourLines

/-! At a terminal cut choose the unique native stamp for each reused
ordinal once. Every older generation on that slot uses the stamp. The
same statement holds at every later cut of any chosen coherent line. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v : Pair.Trace B} {n i j q : Nat}
  {c d : D} {s : S} {x : Stamp} {l : Lines v}

theorem carry (a : Epoch B c (v.channel c) d s j n x) (le : n ≤ i) :
    Epoch B c (v.channel c) d s j i x :=
  ⟨a.reuse,a.original,a.installed,a.paid,Nat.lt_of_lt_of_le a.marked le⟩

def Booked (v : Pair.Trace B) (l : Lines v) (c d : D) (s : S) (n j q : Nat) (x : Stamp) :=
  let f := ((l.line c d).point n).frames
  Aligned B c (v.channel c) d s n j q x f ∧
  ∀ r, Lift.Generations (v.channel c) c d s r n x.mark j q f

theorem booked (done : End v n) (l : Lines v)
    (a : Epoch B c (v.channel c) d s j n x) (lt : q < j) (slot : q%4 = j%4) :
    Booked v l c d s n j q x := by
  have path := ((l.line c d).point n).paired
  have h := align a path lt slot
  exact ⟨h,h.done path (done.done.complete c)⟩

structure Settled (v : Pair.Trace B) (l : Lines v) (n : Nat) : Prop where
  complete : Completed v l n
  epochs : ∀ c d s j, 4 ≤ j → j < (B.slice c).total d s →
    ∃ x, Epoch B c (v.channel c) d s j n x ∧
      (∀ y t, Epoch B c (v.channel c) d s j t y → x = y) ∧
      ∀ i, n ≤ i → ∀ q, q < j → q%4 = j%4 → Booked v l c d s i j q x

theorem settle (cold : v.state 0 = Pair.initial B) (l : Lines v) (done : End v n) :
    Settled v l n := by
  have complete := l.completed cold done
  refine ⟨complete,?_⟩
  intro c d s j reuse lt
  obtain ⟨x,e⟩ := complete.1.allWraps c d s j reuse lt
  exact ⟨x,e,fun _ _ y => e.unique y,fun i ge _ =>
    booked (l.persistent cold done i ge).1.toEnd l (carry e ge)⟩

theorem forever (cold : v.state 0 = Pair.initial B) (l : Lines v) (fair : v.Fair) :
    Eventually (Settled v l) := by
  obtain ⟨k,late⟩ := (contract v cold fair).finish
  exact ⟨k,fun i ge => settle cold l (late i ge)⟩

theorem atTerminal (cold : v.state 0 = Pair.initial B) :
    (∃ n, End v n ∧ Exact v n) ↔ v.Fair ∧ ∃ l : Lines v, Eventually (Settled v l) := by
  rw [terminalIff cold]
  constructor
  · rintro ⟨fair,l,_⟩
    exact ⟨fair,l,forever cold l fair⟩
  · rintro ⟨fair,l,_⟩
    exact ⟨fair,l,(l.witness cold fair).2.1⟩

#assert_proof_axioms carry
#assert_proof_axioms booked
#assert_proof_axioms settle
#assert_proof_axioms forever
#assert_proof_axioms atTerminal
end Q1.Progress.Native.Joint.Mapping
