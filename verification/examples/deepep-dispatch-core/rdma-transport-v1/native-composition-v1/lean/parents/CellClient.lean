import Diagnosis

namespace Q1.Progress.Extra

variable {a : Input} {u : Run a} {k : Site} {w : Word} {l : L}

theorem Scalar.opportunity (h : Scalar u k w l) : Response u k AnyTime (Sees u w l) := by
  intro frequent
  by_cases calls : Often (SameTry u k (Reads u k w l))
  · exact (h calls).weaken fun _ e => ⟨⟨e.1.1,trivial⟩,e.2⟩
  · apply (frequent.eventually (Often.notOften calls)).weaken
    intro i e
    have site : (u.offer i).site = k := e.1.1
    have off : (u.state i).asks a l k ≠ some w := fun ask => e.2 ⟨e.1.1,ask⟩
    refine ⟨e.1,?_⟩
    simp only [Sees,Run.values,World.values,site,ite_eq_right off,Run.cut]

/-- A simple external sufficient provider: only scalar words for each
non-scan actor, without alignment of the two admission lanes. -/
def Cells (u : Run a) :=
  ∀ k, (∀ d, k ≠ .scan d) → ∀ w l, Scalar u k w l

theorem Cells.ordinary (h : Cells u) : Ordinary u := by
  refine ⟨fun _ _ _ => h _ (by simp) _ _,?_,?_,
    fun _ _ => ⟨h _ (by simp) _ _,fun _ => h _ (by simp) _ _⟩⟩
  · intro d s hit
    have cell := h (.submit d s) (by simp) (.ready d s) 0
    apply (cell.opportunity hit).weaken
    intro i e
    refine ⟨e.1,fun _ _ => ?_⟩
    unfold Sees at e
    rw [e.2]
    exact Nat.min_le_right _ _
  · intro d r hit
    have cell := h (.receive d r) (by simp) (.nvlTail d r) 0
    apply (cell.opportunity hit).weaken
    intro i e
    refine ⟨e.1,fun lag => ?_⟩
    unfold Sees at e
    rw [e.2]
    exact lag

theorem JointRetry.cells {m} (h : JointRetry u m) : Cells u := by
  intro site _ word lane hit t
  obtain ⟨i,hi,fired,ask⟩ := hit t
  obtain ⟨j,late,_,same,repeats,now⟩ := h i
  have asks := repeats lane
  rw [same,fired] at asks
  exact ⟨j,by omega,⟨same.trans fired,asks.trans ask⟩,congrFun (congrFun now word) lane⟩

/-- A load contract separated from all scheduling, delivery and copy
assumptions, to compare on general (including unfair) runs. -/
def LoadOnly (u : Run a) := Ordinary u ∧ (∀ d r, VoteAt u d r) ∧ ∀ d r s, Window.Column u d r s

theorem weakerLoad (read : Sufficient u) : LoadOnly u := by
  obtain ⟨n,after⟩ := read
  have exactAt (site) (other : ∀ d s, site ≠ .submit d s) (i) (hi : n ≤ i)
      (fire : u.site i = site) : ExactAt u i := by
    have atI := after i hi
    dsimp only at atI
    rw [fire] at atI
    cases site <;> first | exact atI | exact (other _ _ rfl).elim
  have lift (site) (other : ∀ d s, site ≠ .submit d s) (w l) : Scalar u site w l := by
    intro visits
    obtain he := visits.eventually (Q := fun i => n ≤ i) ⟨n,fun _ hi => hi⟩
    exact he.weaken fun i e => ⟨e.1,congrFun (congrFun (exactAt site other i e.2 e.1.1) w) l⟩
  have simpler := responsive (u := u) ⟨n,after⟩
  refine ⟨⟨fun _ _ _ => lift _ (by simp) _ _,simpler.send,simpler.consume,
    fun _ _ => ⟨lift _ (by simp) _ _,fun _ => lift _ (by simp) _ _⟩⟩,?_,?_⟩
  · intro d r hits
    obtain he := hits.eventually (Q := fun i => n ≤ i) ⟨n,fun _ hi => hi⟩
    exact he.weaken fun i e => ⟨e.1,fun l => congrFun
      (congrFun (exactAt (.scan d) (by simp) i e.2 e.1.1) _) l⟩
  · intro d r s hits
    obtain he := hits.eventually (Q := fun i => n ≤ i) ⟨n,fun _ hi => hi⟩
    apply he.weaken
    intro i e
    refine ⟨e.1,?_⟩
    have now := exactAt (.scan d) (by simp) i e.2 e.1.1
    unfold Checkpoint.observed
    unfold ExactAt at now
    rw [now]; exact Nat.min_le_right _ _

theorem loadSeparation : LoadOnly Submit.stale ∧ ¬ Submit.stale.Visible ∧
    ¬ Submit.stale.FairKind .transport :=
  ⟨weakerLoad Submit.strict.1,Submit.strict.2.1,Submit.strict.2.2.1⟩

theorem scalarFinish (workers : u.Workers) (cells : Cells u)
    (votes : ∀ d r, VoteAt u d r) (columns : ∀ d r s, Window.Column u d r s)
    (delivery : u.FairKind .transport) (copies : u.FairKind .copy) :
    Eventually (fun j => Complete a (u.cut j)) :=
  Window.Fair.completes ⟨⟨workers,cells.ordinary,delivery,copies⟩,votes,columns⟩

#assert_proof_axioms Cells.ordinary
#assert_proof_axioms JointRetry.cells
#assert_proof_axioms loadSeparation
#assert_proof_axioms scalarFinish
end Q1.Progress.Extra
