import BFrames

namespace Q1.Progress.Native
open N9.CoordinatorWindow.Projected (activeLane)
variable {a : Input} {x y : World} {o : Attempt} {d : D} {s : S} {i t : Nat}

/-- This predicate observes a mark becoming covered. It is later than the
first token admission, which has a separate write authorisation theorem. -/
def Installed (x y : World) (d : D) (s : S) (i : Nat) :=
  ¬ ((x.tx s).lane d).board.covers i ∧ ((y.tx s).lane d).board.covers i

def Packed (x y : World) (s : S) (t : Nat) :=
  (x.tx s).packed t = false ∧ (y.tx s).packed t = true

def creditRead (a : Input) (x : World) (o : Attempt) (s : S) (d : D) :=
  x.values a o (.credit d s) (activeLane d)

namespace Frame
variable (f : Frame a x o y)
include f

theorem packSite (rise : Packed x y s t) :
    o.site = .start s t ∧
    (∀ d, t ∈ a.tokens d s →
      a.ticket d s t < (y.tx s).cache d (Input.warp t) + 4 ∧
      (y.tx s).cache d (Input.warp t) ≤ x.heads s d) := by
  have start : o.site = .start s t := by
    obtain ⟨before,after⟩ := rise
    rw [f.tx] at after
    have act : ∃ obs, o.site.tx (x.values a o) s = .start t obs := by
      generalize o.site.tx (x.values a o) s = op at after ⊢
      cases op with
      | rest => simp [Tx.attempt,before] at after
      | mark j d => simp only [Tx.attempt] at after; split at after <;> simp [before] at after
      | start j reads =>
        simp only [Tx.attempt] at after
        split at after
        · by_cases eq : t = j
          · exact ⟨reads,by rw [eq]⟩
          · simp [Tx.reserve,eq,before] at after
        · simp [before] at after
    obtain ⟨_,act⟩ := act
    cases h : o.site <;> simp only [h,Site.tx] at act <;> try contradiction
    all_goals split at act <;> simp_all
  have bound := World.valid f.before
  have h := (bound.tx s).step (bound.credit s) (o.site.tx (x.values a o) s)
  rw [← f.tx] at h
  refine ⟨start,fun d hit => ⟨?_,h.1.cache _ _⟩⟩
  have after := rise.2
  rw [f.tx,start] at after ⊢
  simp only [Site.tx,ite_true,Tx.attempt] at after ⊢
  split at after
  · rename_i go
    rw [ite_eq_left go]
    simp only [Tx.reserve,ite_true,decide_eq_true_eq] at after ⊢
    exact after d hit
  · exact (Bool.false_ne_true (rise.1.symm.trans after)).elim

theorem markSite (add : Installed x y d s i) :
    ∃ t, o.site = .mark s t d ∧ t ∈ a.tokens d s ∧ (x.tx s).packed t = true ∧
      a.ticket d s t = i ∧ ((x.tx s).lane d).held = some i ∧
      ((y.tx s).lane d).held = none ∧
      ∀ k, ((y.tx s).lane d).board.covers k ↔ ((x.tx s).lane d).board.covers k ∨ k = i := by
  obtain ⟨before,after⟩ := add
  rw [f.tx] at after ⊢
  have form : ∃ t, o.site.tx (x.values a o) s = .mark t d ∧
      t ∈ a.tokens d s ∧ (x.tx s).packed t = true := by
    generalize o.site.tx (x.values a o) s = op at after ⊢
    cases op with
    | rest => exact (before after).elim
    | start j reads => simp only [Tx.attempt] at after; split at after <;> exact (before after).elim
    | mark j e =>
      simp only [Tx.attempt] at after
      split at after
      · rename_i ok
        by_cases eq : d = e
        · exact ⟨j,by rw [eq],eq.symm ▸ ok.1,ok.2⟩
        · simp [eq,before] at after
      · exact (before after).elim
  obtain ⟨t,site,hit,packed⟩ := form
  have label : o.site = .mark s t d := by
    cases h : o.site <;> simp only [h,Site.tx] at site <;> try contradiction
    all_goals split at site <;> simp_all
  refine ⟨t,label,hit,packed,?_⟩
  simp only [site,Tx.attempt,hit,packed,and_self,ite_true] at after ⊢
  have ok := World.valid f.before
  obtain ⟨held,same,released,all⟩ :=
    cover_mark ((ok.tx s).lane d) (ok.credit s d) ((ok.tx s).room d) before after
  exact ⟨same,same ▸ held,released,all⟩

end Frame

theorem old_slot {q i : Nat} (old : q < i) (same : q % 4 = i % 4) :
    q + 4 ≤ i ∧ q / 4 < i / 4 := by omega

theorem earlierDone (f : Frame a x o y) (rise : Packed x y s t)
    (hit : t ∈ a.tokens d s) {q : Nat} (old : q < a.ticket d s t)
    (same : q % 4 = a.ticket d s t % 4) :
    q < (y.tx s).cache d (Input.warp t) ∧
      (y.tx s).cache d (Input.warp t) ≤ x.heads s d ∧
      ∀ r, q < (x.ports d r).report s := by
  obtain ⟨lo,hi⟩ := (f.packSite rise).2 d hit
  have diff := (old_slot old same).1
  have before : q < (y.tx s).cache d (Input.warp t) := by omega
  have ok := World.valid f.before
  exact ⟨before,hi,fun r => Nat.lt_of_lt_of_le before
    (Nat.le_trans hi (Nat.le_trans (ok.wire d s).grants.bound (ok.issued d r s)))⟩

#assert_proof_axioms Frame.packSite
#assert_proof_axioms Frame.markSite
#assert_proof_axioms earlierDone
end Q1.Progress.Native
