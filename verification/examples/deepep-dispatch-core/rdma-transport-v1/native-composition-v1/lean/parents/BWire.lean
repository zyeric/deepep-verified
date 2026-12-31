import BFrames

namespace Q1.Progress.Native.Frame
variable {a : Input} {x y : World} {o : Attempt} {d : D} {s : S}
variable (f : Frame a x o y)
include f

theorem published (up : x.tails d s < y.tails d s) :
    o.site = .deliver d s ∧
    (x.wire d s).data = y.tails d s :: (y.wire d s).data := by
  have after := (f.data d s).2.1
  unfold World.tails at up ⊢
  have site : o.site = .deliver d s := by
    rw [after] at up
    have act : o.site.wire (x.values a o) d s = .deliver := by
      generalize o.site.wire (x.values a o) d s = op at up ⊢
      cases op <;> simp only [Wire.attempt] at up <;> try rfl
      all_goals (try split at up) <;> exact (Nat.lt_irrefl _ up).elim
    cases h : o.site <;> simp only [h,Site.wire] at act <;> try contradiction
    all_goals split at act <;> simp_all
  obtain ⟨_,_,_,payload⟩ := f.data d s
  refine ⟨site,?_⟩
  rw [after,payload,site]
  rw [after,site] at up
  simp only [Site.wire,and_self,ite_true,Wire.attempt] at up ⊢
  cases h : (x.wire d s).data <;> simp_all

theorem submitted (up : (x.wire d s).sent < (y.wire d s).sent) :
    o.site = .submit d s ∧
      (y.wire d s).data = (x.wire d s).data ++ [(y.wire d s).sent] ∧
      (y.wire d s).sent = min ((x.wire d s).sent+2) (a.total d s) ∧
      ((y.wire d s).sent = (x.wire d s).sent+2 ∨
       (y.wire d s).sent = (x.wire d s).sent+1 ∧ (y.wire d s).sent = a.total d s) := by
  have after := (f.data d s).1
  have site : o.site = .submit d s := by
    rw [after] at up
    have act : ∃ v, o.site.wire (x.values a o) d s = .submit v := by
      generalize o.site.wire (x.values a o) d s = op at up ⊢
      cases op <;> simp only [Wire.attempt] at up <;> try exact ⟨_,rfl⟩
      all_goals (try split at up) <;> exact (Nat.lt_irrefl _ up).elim
    obtain ⟨_,act⟩ := act
    cases h : o.site <;> simp only [h,Site.wire] at act <;> try contradiction
    all_goals split at act <;> simp_all
  have cap := ((World.valid f.before).tx s).bound d
  change x.ready d s ≤ a.total d s at cap
  obtain ⟨_,_,_,payload⟩ := f.data d s
  refine ⟨site,?_⟩
  rw [after,payload,site]
  rw [after,site] at up
  simp only [Site.wire,and_self,ite_true,Wire.attempt] at up ⊢
  split at up
  · rename_i fire
    rw [ite_eq_left fire]
    exact ⟨rfl,by dsimp only; omega,by dsimp only; omega⟩
  · exact (Nat.lt_irrefl _ up).elim

theorem destination (off : ∀ s t, o.site ≠ .mark s t d) (s : S) :
    (y.tx s).lane d = (x.tx s).lane d := by
  rw [f.tx]
  cases site : o.site <;> simp only [Site.tx] <;> try rfl
  · split <;> try rfl
    simp only [Tx.attempt]
    split <;> rfl
  · rename_i u t e
    have diff : d ≠ e := by intro eq; subst e; exact off u t site
    split <;> try rfl
    simp only [Tx.attempt]
    split <;> simp [diff]

#assert_proof_axioms published
#assert_proof_axioms submitted
#assert_proof_axioms destination
end Q1.Progress.Native.Frame
