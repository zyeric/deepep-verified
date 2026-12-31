import BNoSilent

/-! A specific tagged event in its own microstep interval, visible
at the same index at every later cut of the supplied stream. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v : Pair.Trace B} {l : Lines v} {c d : D} {s : S} {b : Lift.Tag}
  {i j k h : Nat}

def size (l : Lines v) (c d : D) (i : Nat) := ((l.line c d).point i).frames.length

theorem sizeMono (l : Lines v) (c d) (le : i ≤ j) : size l c d i ≤ size l c d j := by
  obtain ⟨rest,eq,_⟩ := (l.line c d).later le
  unfold size
  rw [eq,List.length_append]
  exact Nat.le_add_right _ _

structure Location (l : Lines v) (c d : D) (s : S) (b : Lift.Tag) (i k : Nat) : Prop where
  event : b ∈ Lift.expected (v.channel c) d s i
  lower : size l c d i ≤ k
  upper : k < size l c d (i+1)
  exact : ∀ n, i < n → Lift.LabelAt s ((l.line c d).point n).frames k b

theorem location (l : Lines v) (hit : b ∈ Lift.expected (v.channel c) d s i) :
    ∃ k, Location l c d s b i k := by
  obtain ⟨extra,eq,_,act⟩ := (l.line c d).follows i
  have mem : b ∈ Lift.labels s extra := (act s).symm ▸ hit
  obtain ⟨f,seen,label⟩ := List.mem_flatMap.mp mem
  obtain ⟨index,rfl⟩ := List.mem_iff_get.mp seen
  let k := size l c d i + index.val
  have lo : size l c d i ≤ k := Nat.le_add_right _ _
  have hi : k < size l c d (i+1) := by
    unfold k size
    rw [eq,List.length_append]
    exact Nat.add_lt_add_left index.isLt _
  refine ⟨k,hit,lo,hi,?_⟩
  intro n le
  obtain ⟨tail,frames,_⟩ := (l.line c d).later le
  refine ⟨extra.get index,?_,label⟩
  rw [frames,List.getElem?_append_left (show k < ((l.line c d).point (i+1)).frames.length from hi),
    eq,List.getElem?_append_right (show ((l.line c d).point i).frames.length ≤ k from lo)]
  change extra[size l c d i + index.val - size l c d i]? = _
  rw [Nat.add_sub_cancel_left,List.getElem?_eq_getElem index.isLt]
  rfl

theorem Location.ordered {t : S} {a : Lift.Tag} (x : Location l c d s b i k)
    (y : Location l c d t a j h) (lt : i < j) : k < h :=
  Nat.lt_of_lt_of_le x.upper (Nat.le_trans (sizeMono l c d lt) y.lower)

theorem Location.unique {t : S} {a : Lift.Tag} (x : Location l c d s b i k)
    (y : Location l c d t a j k) : i = j :=
  Nat.le_antisymm (Nat.le_of_not_gt fun lt => Nat.lt_irrefl _ (y.ordered x lt))
    (Nat.le_of_not_gt fun lt => Nat.lt_irrefl _ (x.ordered y lt))

theorem locate (all : RoutedAll B) (l : Lines v) (h : Advance v c i) :
    ∃ d s b k, Location l c d s b i k := by
  obtain ⟨d,s,b,hit⟩ := visible all h
  exact ⟨d,s,b,location l hit⟩

#assert_proof_axioms sizeMono
#assert_proof_axioms location
#assert_proof_axioms Location.ordered
#assert_proof_axioms Location.unique
#assert_proof_axioms locate
end Q1.Progress.Native.Joint.Mapping
