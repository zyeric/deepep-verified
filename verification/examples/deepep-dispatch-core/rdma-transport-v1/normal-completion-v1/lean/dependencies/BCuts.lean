import BVerified

/-! Account for each strict change at its own global time. Splicing a
known prehistory shifts only the suffix, with no compression of retries. -/
namespace Q1.Progress.Native.Joint.Potential
variable {B : Launch} {v w : Pair.Trace B} {p : List Choice} {z : Pair.State}

theorem ordered (v : Pair.Trace B) (t n) :
    (changes v t n).Pairwise (· < ·) ∧ (changes v t n).Nodup := by
  suffices h : (changes v t n).Pairwise (· < ·) from
    ⟨h,List.nodup_iff_pairwise_ne.mpr (h.imp fun lt => Nat.ne_of_lt lt)⟩
  unfold changes
  apply List.Pairwise.filter
  exact List.pairwise_map.mpr
    (List.pairwise_lt_range.imp fun lt => Nat.add_lt_add_left lt _)

theorem windows (v : Pair.Trace B) (t n m) :
    changes v t (n+m) = changes v t n ++ changes v (t+n) m := by
  simp only [changes,List.range_add,List.map_append,List.filter_append,List.map_map,
    Function.comp_def,Nat.add_assoc]

theorem shifted (h : Joined p v w) (t n : Nat) :
    changes w (p.length+t) n = (changes v t n).map (p.length + ·) := by
  have profile : useful w ∘ (p.length + ·) = useful v := by
    funext i
    simp only [Function.comp_apply,useful,Nat.add_assoc,h.state]
  have reindex : ((List.range n).map (fun i => p.length+t+i)) =
      ((List.range n).map (fun i => t+i)).map (p.length + ·) := by
    simp only [List.map_map,Function.comp_def,Nat.add_assoc]
  rw [changes,reindex,List.filter_map,profile]
  rfl

theorem sameList (a : Realizes v p) (b : Realizes w p) :
    changes v 0 p.length = changes w 0 p.length := by
  have matchState := agrees a.init b.init (a.keeps.trans b.keeps.symm)
  unfold changes
  apply List.filter_congr
  intro i member
  obtain ⟨k,mem,eq⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp mem
  simp only [useful,(matchState i (by omega)).2,(matchState (i+1) (by omega)).2]

theorem fixed (ran : Global B p z) :
    ∃ xs : List Nat, xs.Pairwise (· < ·) ∧ xs.Nodup ∧
      weight B (Pair.initial B) + xs.length ≤ weight B z ∧
      ∀ w : Pair.Trace B, Realizes w p →
        (∀ i, i ∈ xs ↔ i < p.length ∧ Advance w (w.offer i).channel i) ∧
        ∀ n, changes w 0 (p.length+n) = xs ++ changes w p.length n := by
  have good := continuation ran
  let v := extend B p
  have v0 := good.properties.cold
  have a : Realizes v p := ⟨v0,good.same⟩
  have order := ordered v 0 p.length
  have low := count v 0 p.length
  rw [Nat.zero_add,show v.state 0 = Pair.initial B from v0,show v.state p.length = z from good.anchor]
    at low
  refine ⟨_,order.1,order.2,low,?_⟩
  intro w b
  rw [sameList a b]
  refine ⟨fun i => ?_,fun n => ?_⟩
  · simp only [each b.init,Nat.zero_add,Nat.zero_le,true_and]
  · rw [windows,Nat.zero_add]

#assert_proof_axioms ordered
#assert_proof_axioms windows
#assert_proof_axioms shifted
#assert_proof_axioms sameList
#assert_proof_axioms fixed
end Q1.Progress.Native.Joint.Potential
