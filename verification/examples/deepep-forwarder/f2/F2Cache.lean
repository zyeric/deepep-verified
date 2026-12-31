import F2Queue

namespace ForwardCredit
open CommVerify CommVerify.Readers
variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {w : Warp} {op : Action n} {i : Nat}

/-- This monotonicity is about the time of a load. Its value is
allowed to decrease. Each warp has a separate such clock. -/
def stamp (s : State n) (w : Warp) := ((s.cache w).readAt.map Nat.succ).getD 0

theorem clockBound (run : Reached g s) (w : Warp) : stamp s w ≤ s.now := by
  induction run with
  | initial => exact Nat.le_refl _
  | @step a _ _ act ih =>
    obtain ⟨_,edge⟩ := act
    cases edge with
    | @observe u pay _ =>
      by_cases same : w = u
      · subst u
        simp [stamp]
      simpa [stamp,same] using Nat.le_succ_of_le ih
    | _ => exact Nat.le_succ_of_le ih

theorem stampMono (w : Warp) (run : Reached g s) (edge : Step g s op t) :
    stamp s w ≤ stamp t w := by
  cases edge with
  | @observe u p _ =>
    by_cases same : w = u
    · subst u
      simpa [stamp] using Nat.le_succ_of_le (clockBound run w)
    simp [stamp,same]
  | _ => exact Nat.le_refl _

theorem lastLoad (run : Run g s fs) (w : Warp) (j : Fin fs.length) {p : Payment}
    (read : (fs.get j).action = .observe w p) :
    j.val < stamp s w := by
  have edge := run.edge_at j
  rw [read] at edge
  have bound := afterBound run (fun u => stamp u w) (stampMono w) j
  have same : stamp (fs.get j).after w = j.val + 1 := by
    rw [←timeAt run j]
    generalize (fs.get j).before = u at edge ⊢
    generalize (fs.get j).after = v at edge ⊢
    cases edge
    simp [stamp]
  rw [same] at bound
  exact Nat.lt_of_succ_le bound

theorem newest (valid : Valid g) (run : Run g s fs) (positive : 0 < s.observed w) :
    ∃ x a b c, Origin g fs w (s.cache w) x a b c ∧
      (∀ j p, (fs.get j).action = .observe w p → j.val ≤ c.val) ∧
      ActiveRead (fs.take a.val) (s.observed w) ∧
      ∀ k, ActiveRead (fs.take a.val) k → s.observed w ≤ k := by
  obtain ⟨x,a,b,c,h⟩ := origin valid run positive
  have close := run.edge_at a
  rw [h.commit] at close
  have inc := ((History.valid valid.positive (history valid (run.before_at b))).saved
    x h.fromIssue).advances
  rw [h.pre,h.post] at inc
  have paid := paidMinimum valid (run.before_at a) close inc
  have value : s.observed w = (fs.get a).after.issued := h.amount.trans (congrArg Credit.head h.post)
  refine ⟨x,a,b,c,h,?_,by rw [value]; exact paid.1,by rw [value]; exact paid.2.1⟩
  intro j p earlier
  have bound := lastLoad run w j earlier
  simp [stamp,h.cached] at bound
  omega

theorem freshChoice (run : Reached g s) : ∃ p ∈ s.arrivals, p.amount = s.applied := by
  induction run with
  | initial => exact ⟨{},by simp [initial],rfl⟩
  | step _ act ih =>
    obtain ⟨_,edge⟩ := act
    cases edge with
    | applyCredit => exact ⟨_,List.mem_cons_self,rfl⟩
    | _ => exact ih

/-- At a spacious cut, a fresh load followed by the same warp's
installation is locally possible. This is silent on external service
and on ownership of the ticket by an actual sender. -/
theorem canInstall (run : Reached g s) (warp : Warp) (limit : i < g.count)
    (absent : s.installed i = false) (space : i < s.applied + g.cap)
    (pos : 0 < g.cap) :
    ∃ p t u, Step g s (.observe warp p) t ∧ t.observed warp = s.applied ∧
      Step g t (.land warp i) u ∧ u.installed i = true := by
  obtain ⟨p,mem,same⟩ := freshChoice run
  let t := {s with cache := Completion.bind s.cache warp ⟨p,some s.now⟩,now := s.now+1}
  have eq : t.observed warp = s.applied := by simp [t,State.observed,same]
  refine ⟨p,t,_,.observe mem,eq,.land limit absent (by omega),?_⟩
  simp

#assert_proof_axioms newest
#assert_proof_axioms canInstall
end ForwardCredit
