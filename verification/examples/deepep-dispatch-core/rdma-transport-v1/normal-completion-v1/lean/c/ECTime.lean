import ECStage
import ECSerialCut
import O1SerialRead

/-! A clock refinement for the *given* consumed projection. Micropositions
are part of this stronger reference program. Within a receiver request,
successive j process the one reused receiver tile in order. No wall-clock
or inter-thread edge is inferred for an external implementation. -/
namespace EveningC.Reference
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {x y : Row v d n} {t u : Stage}

noncomputable def clock (cold : v.state 0 = Pair.initial B) (x : Row v d n) : Clocks :=
  (line cold x.actual).choose

theorem clocked (cold : v.state 0 = Pair.initial B) (x : Row v d n) :
    Line v d x.r n x.item (clock cold x) := (line cold x.actual).choose_spec

theorem finishMono {i j : Clocks} (a : Line v d x.r n x.item i)
    (b : Line v d y.r n y.item j) (same : Owner x y)
    (old : x.item.point.index < y.item.point.index) : i.finish ≤ j.finish := by
  have left := a.path.finish
  rw [same.1,same.2] at left
  apply Nat.le_of_not_lt
  intro rev
  exact Nat.not_lt_of_ge left.1 (Nat.lt_trans old
    (Nat.lt_of_lt_of_le b.path.finish.2 (takenMono _ _ _ _ _ rev)))

variable (cold : v.state 0 = Pair.initial B)

noncomputable def start (x : Row v d n) : Stage → Time
  | .rdma _ => (2*(clock cold x).land,0)
  | .slot _ => (2*(clock cold x).copy,5)
  | .tile _ => (2*(clock cold x).finish,5*x.item.point.index+1)
  | .output _ => (2*(clock cold x).finish,5*x.item.point.index+3)

noncomputable def stop (x : Row v d n) : Stage → Time
  | .rdma _ => (2*(clock cold x).copy,0)
  | .slot _ => (2*(clock cold x).finish,5*x.item.point.index)
  | .tile _ => (2*(clock cold x).finish,5*x.item.point.index+2)
  | .output _ => (2*n,0)

theorem start_unique (same : cell y u = cell x t) (which : ticket y u = ticket x t) :
    start cold y u = start cold x t := by
  cases u <;> cases t <;> simp only [cell,Cell.rdma.injEq,Cell.nvl.injEq,Cell.tile.injEq,
    Cell.output.injEq,reduceCtorEq] at same <;> try contradiction
  · obtain ⟨c,s,_,_⟩ := same
    simp only [ticket] at which
    have h := (clocked cold y).wire
    rw [c,s,which] at h
    simp only [start,(h.unique (clocked cold x).wire).2]
  · rw [sameEntry (x := y) (y := x) same.1 same.2.1 which]
    rfl
  · rw [sameEntry (x := y) (y := x) same.1 same.2.1 which]
    rfl
  · rename_i _ f
    have eq := rowUnique (x := y) (y := x) f (by
      simp only [cell,Cell.output.injEq]
      exact ⟨same.1,same.2.1,trivial⟩)
    rw [eq]
    rfl

theorem readAfter (x : Row v d n) (t : Stage) : lt (start cold x t) (stop cold x t) := by
  have chain := (clocked cold x).ordered
  cases t with
  | rdma => exact .inl (show 2*(clock cold x).land < 2*(clock cold x).copy by omega)
  | slot => exact .inl (show 2*(clock cold x).copy < 2*(clock cold x).finish by omega)
  | tile => exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  | output => exact .inl (show 2*(clock cold x).finish < 2*n by omega)

theorem separated (same : cell x t = cell y t) (old : ticket x t < ticket y t) :
    lt (stop cold x t) (start cold y t) := by
  have a := clocked cold x
  have b := clocked cold y
  have o := a.ordered
  have p := b.ordered
  cases t <;> simp only [cell,Cell.rdma.injEq,Cell.nvl.injEq,Cell.tile.injEq,
    Cell.output.injEq] at same <;> simp only [ticket] at old <;>
    simp only [stop,start,lt]
  · have h := (a.rdmaReuse b same.1 same.2.1 old same.2.2.1).1
    omega
  · have g := b
    rw [← same.2.1] at g
    have h := (a.nvlReuse g same.1 old same.2.2.1).1
    omega
  · have h := finishMono a b ⟨same.1,same.2.1⟩ old
    omega
  · omega

open scoped Classical

noncomputable def putTime (d : D) (n : Nat) (z : Cell) (q : Nat) : Time :=
  if h : Ideal.Present v d n z q then start cold h.choose h.choose_spec.choose else (0,0)

theorem put_clock (x : Row v d n) (t : Stage) :
    putTime cold d n (cell x t) (ticket x t) = start cold x t := by
  have h : Ideal.Present v d n (cell x t) (ticket x t) := ⟨x,t,rfl,rfl⟩
  rw [putTime,dite_eq_left h]
  exact start_unique cold h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2

#assert_proof_axioms finishMono
#assert_proof_axioms put_clock
#assert_proof_axioms separated
#print axioms separated
end EveningC.Reference
