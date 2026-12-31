import OneException

/-! No fixed latency follows even if active readers and the scanner keep
working. Preserve an arbitrary number of *actual* bad passes, including
their bounded joint retries, before changing to the fresh cyclic suffix. -/
namespace Q1.Progress.Extra
variable {a : Input} (u : Run a) (n : Nat)

theorem oldOffer (i) (hi : i < n) : (resume u n).offer i = u.offer i := ite_eq_left hi
theorem oldCut (i) (hi : i ≤ n) : (resume u n).cut i = u.cut i := by
  rw [Run.cut,before u n i hi]; rfl
theorem oldSite (i) (hi : i < n) : (resume u n).site i = u.site i :=
  congrArg Attempt.site (oldOffer _ _ i hi)

theorem oldValues (i) (hi : i < n) : (resume u n).values i = u.values i := by
  rw [Run.values,oldOffer _ _ _ hi,before _ _ _ (Nat.le_of_lt hi)]; rfl

theorem oldExact (i) (hi : i < n) (ok : ExactAt u i) : ExactAt (resume u n) i := by
  unfold ExactAt
  rw [oldValues _ _ _ hi,oldCut _ _ _ (Nat.le_of_lt hi)]
  exact ok

namespace Reports

/-- Cut before the first bad sample in an odd pass. The last bad sample
was in row zero, and its partner in this pass was already seen. -/
def stop (rounds : Nat) := 18*(2*rounds+1)+2
def bad (k : Nat) := 18*k+pos k

theorem room {p k} (early : bad k < stop p) : bad k+18 < stop p := by
  unfold bad pos Rows.pos stop at *
  by_cases last : k = 2*p
  · rw [last]; omega
  · omega

variable (large : 4 < a.total 0 0)
include large

theorem stillJoint (p : Nat) : JointRetry (resume (trace a) (stop p)) 18 := by
  let v := resume (trace a) (stop p)
  intro i
  by_cases clean : ∀ l, (v.offer i).sample l = none
  · exact ⟨i,Nat.le_refl _,Nat.le_add_right _ _,rfl,fun _ => rfl,
      funext fun w => funext fun l => World.latestLane _ _ _ _ _ (clean l)⟩
  have early : i < stop p := by
    apply Classical.byContradiction
    intro late
    have eq : v.offer i = fresh (cycle (roster a) .idle i) := ite_eq_right late
    exact clean (fun l => by rw [eq]; rfl)
  have lag : ∃ l, ((trace a).offer i).sample l ≠ none := by
    apply Classical.byContradiction
    intro no
    apply clean
    intro l
    change ((resume _ _).offer _).sample _ = _
    rw [oldOffer _ _ i early]
    exact Classical.byContradiction fun ne => no ⟨l,ne⟩
  obtain ⟨l,old⟩ := lag
  obtain ⟨k,rfl,_⟩ := oldAt i l old
  have later : 18*(k+1)+pos k < stop p := by
    rw [show 18*(k+1)+pos k = bad k+18 by unfold bad; omega]
    exact room early
  refine ⟨18*(k+1)+pos k,by omega,by omega,?_,?_,oldExact _ _ _ later (next a k)⟩
  · rw [oldSite _ _ _ early,oldSite _ _ _ later]
    exact (asks large (k+1) k 0).1.trans (asks large k k 0).1.symm
  · intro r
    rw [oldSite _ _ _ early,oldSite _ _ _ later,
      before _ _ _ (Nat.le_of_lt early),before _ _ _ (Nat.le_of_lt later)]
    exact (asks large (k+1) k r).2.trans (asks large k k r).2.symm

omit large in
def Delayed (u : Run a) (budget base : Nat) :=
  (∀ i, 18*base ≤ i → i ≤ 18*(base+budget) → u.cut i = u.cut (18*base) ∧
    Ready a (u.cut i) (.issue 0 0) ∧ ¬ Complete a (u.cut i)) ∧
  (∀ k, base ≤ k → k < base+budget →
    let t := bad k
    let word := Word.report 0 (Rows.row k) 0
    (u.state t).asks a 0 (u.site t) = some word ∧ u.values t word 0 = 0 ∧
    word.value (u.cut t) = 4 ∧ ExactAt u (t+18))

theorem long (budget : Nat) :
    ∃ v : Run a, v.state 0 = World.initial a ∧ Local.Fair v ∧ v.Fair ∧ JointRetry v 18 ∧
      ∃ base j, 18*(base+budget) < j ∧ Delayed v budget base ∧
        Complete a (v.cut j) ∧ (∀ d r, v.Account d r j) ∧
        CommVerify.replay (World.tick a) ((List.range j).map v.offer) (World.initial a) =
          some (v.state j) := by
  obtain ⟨n,steady⟩ := (trace a).settles
  obtain ⟨m,late⟩ := real large
  have never := (sole large).1.stuck
  let base := max m n
  let p := base+budget
  let v := resume (trace a) (stop p)
  have f : v.Fair := Extra.fair (trace a) (stop p)
  obtain ⟨j,done,events,replay,_⟩ := v.actualFinish rfl f
  have after : 18*p < j := by
    apply Nat.lt_of_not_ge
    intro early
    have eq : v.cut j = (trace a).cut j := oldCut _ _ _ (by unfold stop; omega)
    rw [eq] at done
    exact never j done
  refine ⟨v,rfl,Local.iff_fair.mpr f,f,stillJoint large p,base,j,after,⟨?_,?_⟩,done,events,replay⟩
  · intro i lo hi
    have le : n ≤ 18*base := by unfold base; omega
    have same : v.cut i = (trace a).cut i := oldCut _ _ _ (by unfold stop p; omega)
    have start : v.cut (18*base) = (trace a).cut (18*base) :=
      oldCut _ _ _ (by unfold stop p; omega)
    rw [same,start]
    have flat : Plateau (trace a) i := ⟨fun r hr => steady r i (by omega) (by omega)⟩
    obtain ⟨_,_,_,_,en,_⟩ := full large flat
    exact ⟨steady i _ (by omega) le,en,never _⟩
  · intro k lo hi
    have old : bad k < stop p := by
      have := small k
      unfold bad stop p; omega
    obtain ⟨ask,wrong,current,fresh⟩ := late k (Nat.le_trans (Nat.le_max_left _ _) lo)
    refine ⟨?_,?_,?_,oldExact _ _ _ (room old) fresh⟩
    · rw [oldSite _ _ _ old,before _ _ _ (Nat.le_of_lt old)]; exact ask
    · rw [oldValues _ _ _ old]; exact wrong
    · rw [oldCut _ _ _ (Nat.le_of_lt old)]; exact current

#assert_proof_axioms stillJoint
#assert_proof_axioms long
end Reports
end Q1.Progress.Extra
