import BMark

/-! Actual sender cache reads at the active lane. A raw sample can be
strictly between two committed heads. This file only proves a bound. -/
namespace Q1.Progress.Native
open N9.CoordinatorWindow.Projected (activeLane laneSource)
variable {a : Input} {x y : World} {o : Attempt} {d : D} {s : S} {t : Nat} {w : W}

structure Samples (a : Input) (x : World) (o : Attempt) (d : D) (s : S) (t : Nat) : Prop where
  site : o.site = .start s t
  route : t ∈ a.tokens d s
  openToken : (x.tx s).packed t = false
  prior : (x.tx s).prior a s t
  blocked : (x.tx s).cache d (Input.warp t) + 4 ≤ a.ticket d s t

theorem Samples.asked (r : Samples a x o d s t) :
    x.asks a (activeLane d) o.site = some (.credit d s) := by
  have eq : laneSource (activeLane d) = d := by
    unfold laneSource
    rw [dite_eq_left (show (activeLane d).val < 2 from d.isLt)]
    rfl
  simp only [r.site,World.asks,eq]
  exact ite_eq_left ⟨d.isLt,r.route,r.openToken,r.prior,r.blocked⟩

theorem Samples.value (r : Samples a x o d s t) :
    creditRead a x o s d =
      min ((o.sample (activeLane d)).getD (x.heads s d)) (x.heads s d) := by
  simp only [creditRead,World.values,r.asked,ite_true]
  rw [r.site]
  rfl

theorem Samples.cache (r : Samples a x o d s t) (f : Frame a x o y) :
    (y.tx s).cache d (Input.warp t) = creditRead a x o s d := by
  have small := List.mem_range.mp (List.mem_filter.mp r.route).1
  have val : creditRead a x o s d ≤ x.heads s d := by rw [r.value]; exact Nat.min_le_right _ _
  rw [f.tx,r.site]
  simp only [Site.tx,ite_true,Tx.attempt,small,r.openToken,r.prior,and_self,Tx.reserve,
    Tx.sample,r.route,r.blocked]
  exact Nat.min_eq_left val

theorem Frame.cacheChanged (f : Frame a x o y)
    (ne : (y.tx s).cache d w ≠ (x.tx s).cache d w) :
    ∃ t, w = Input.warp t ∧ Samples a x o d s t ∧ (y.tx s).cache d w = creditRead a x o s d := by
  rw [f.tx] at ne
  cases h : o.site <;> simp only [h,Site.tx] at ne <;> try exact (ne rfl).elim
  · rename_i u t
    split at ne
    · rename_i eq
      subst u
      simp only [Tx.attempt] at ne
      split at ne
      · rename_i guard
        simp only [Tx.reserve] at ne
        split at ne
        · rename_i same
          subst w
          simp only [Tx.sample] at ne
          split at ne
          · rename_i route
            have read : Samples a x o d s t := ⟨h,route.1,guard.2.1,guard.2.2,route.2⟩
            exact ⟨t,rfl,read,read.cache f⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · split at ne
    · simp only [Tx.attempt] at ne
      split at ne <;> contradiction
    · contradiction

theorem origin (u : Run a) (cold : u.state 0 = World.initial a) {n : Nat}
    (pos : 0 < ((u.state n).tx s).cache d w) :
    ∃ i t, i < n ∧ w = Input.warp t ∧ Samples a (u.state i) (u.offer i) d s t ∧
      creditRead a (u.state i) (u.offer i) s d = ((u.state n).tx s).cache d w ∧
      ∀ j, i < j → j ≤ n → ((u.state j).tx s).cache d w = ((u.state n).tx s).cache d w := by
  induction n with
  | zero => rw [cold] at pos; exact (Nat.lt_irrefl 0 pos).elim
  | succ n ih =>
    by_cases eq : ((u.state (n+1)).tx s).cache d w = ((u.state n).tx s).cache d w
    · rw [eq] at pos ⊢
      obtain ⟨i,t,lt,warp,read,value,later⟩ := ih pos
      refine ⟨i,t,by omega,warp,read,value,?_⟩
      intro j lo hi
      by_cases last : j = n+1
      · exact last.symm ▸ eq
      · exact later j lo (by omega)
    · obtain ⟨t,warp,r,val⟩ := (frame (u.reached n) (u.step n)).cacheChanged eq
      refine ⟨n,t,by omega,warp,r,val.symm,?_⟩
      intro j lo hi
      rw [show j = n+1 by omega]

#assert_proof_axioms Samples.asked
#assert_proof_axioms Samples.value
#assert_proof_axioms Samples.cache
#assert_proof_axioms Frame.cacheChanged
#assert_proof_axioms origin
end Q1.Progress.Native
