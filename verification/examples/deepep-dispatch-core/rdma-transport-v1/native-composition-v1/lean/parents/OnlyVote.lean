import JointReread

/-! Localize the obstruction. The counterfactual cut below is used to
state which equations hold; it does not insert an event in the run. -/
namespace Q1.Progress.Extra

variable {a : Input} {u : Run a} {q : Cut}

theorem needsOfSite (k : Work) (clean : ∀ i, k.uses (u.site i) = true → ExactAt u i) :
    Needs u k := by
  have lift (site p test) (related : k.uses site = true)
      (sufficesHere : ∀ i, ExactAt u i → test i) : Response u site p test :=
    fun hits => hits.weaken fun i e =>
      ⟨e,sufficesHere i (clean i (by rw [e.1]; exact related))⟩
  have same (site p) (related : k.uses site = true) : Response u site p (ExactAt u) :=
    lift site p _ related fun _ => id
  cases k with
  | pack s => exact fun t => same _ _ (by simp [Work.uses])
  | deliver | apply => trivial
  | send d s =>
    apply lift _ _ _ (by simp [Work.uses])
    intro i e _ _
    unfold ExactAt at e
    rw [e]
    exact Nat.min_le_right _ _
  | consume d r =>
    apply lift _ _ _ (by simp [Work.uses])
    intro i e gap
    unfold ExactAt at e
    rw [e]; exact gap
  | issue d _ | exit d => exact fun _ => same _ _ (by simp [Work.uses])
  | forward d r | post d r | retire d r => exact fun _ => same _ _ (by simp [Work.uses])

/-- Only bit zero is overwritten. This is a test on the real cut. -/
def withVote (q : Cut) : Cut := {q with exited := fun d => if d = 0 then true else q.exited d}

theorem missingExit (v : Valid a q) (off : q.exited 0 = false)
    (none : ∀ k, k ≠ .exit 0 → ¬ Ready a q k) : Complete a (withVote q) := by
  have retired : ∀ r, (q.port 0 r).retired = true := by
    apply Classical.byContradiction
    intro notYet
    have all (k) : ¬ Ready a q k := by
      by_cases only : k = .exit 0
      · subst k; exact fun h => notYet h.2
      · exact none k only
    exact Bool.false_ne_true (off.symm.trans ((noStall v all).exited 0))
  have valid : Valid a (withVote q) := by
    refine ⟨v.links,v.owners,v.issued,v.inspected,v.packed,?_⟩
    intro d ex
    by_cases atZero : d = 0
    · subst d; exact retired
    · exact v.stopped d (by simpa [withVote,atZero] using ex)
  apply noStall valid
  intro k
  have guard := none k
  cases k with
  | exit d =>
    by_cases atZero : d = 0
    · subst d; simp [Ready,withVote]
    · simpa [Ready,withVote,atZero] using none (.exit d) (by simp [atZero])
  | _ => exact guard (by intro bad; cases bad)

namespace Rows
variable (a : Input)

theorem elsewhere (i) (off : (trace a).site i ≠ .scan 0) : ExactAt (trace a) i := by
  funext w l
  apply World.latestLane
  apply Classical.byContradiction
  intro someValue
  obtain ⟨k,rfl,_⟩ := oldAt a i l someValue
  exact off (asks a k k l).1

theorem bothLive (i) (live : ∀ r, (((trace a).cut i).port 0 r).retired = false) :
    ExactAt (trace a) i := by
  funext w l
  by_cases fresh : ((trace a).offer i).sample l = none
  · exact World.latestLane _ _ _ _ _ fresh
  obtain ⟨k,rfl,rfl⟩ := oldAt a i l fresh
  have ask := (asks a k k 30).2
  have hit : ((trace a).offer (18*k+pos k)).site = .scan 0 := (asks a k k 30).1
  rw [(asks a k k 30).1] at ask
  by_cases same : w = .retired 0 (row k)
  · subst w
    exact (old a k).trans (by simp [current,Word.value,live])
  · simp [Run.values,World.values,hit,ask,Ne.symm same,current,Run.cut]

theorem noOther {n} (steady : Plateau (trace a) n) :
    ∀ k, k ≠ .exit 0 → ¬ Ready a ((trace a).cut n) k := by
  intro k except
  have scheduled (op) : (trace a).Schedules op := fun site _ => schedule a _ site rfl
  by_cases here : k.uses (.scan 0) = true
  · have known : ∃ s, k = .issue 0 s := by
      cases k <;> simp [Work.uses] at here except ⊢
      all_goals simp_all
    obtain ⟨s,rfl⟩ := known
    intro ready
    have live := (waitingLive ((trace a).valid n) ready.1).2
    have pre : (trace a).Suffix n := by
      refine ⟨steady.same,fun i hi => bothLive a i ?_⟩
      rw [steady.same i hi]; exact live
    exact pre.noIssue 0 s (scheduled _) ready
  · refine steady.silent k (scheduled _) (needsOfSite _ ?_)
    intro i rel
    exact elsewhere a i fun zero => here (by rw [zero] at rel; exact rel)

theorem onlyExit :
    Eventually (fun i => Complete a (withVote ((trace a).cut i))) ∧
      (∀ i, ((trace a).cut i).exited 0 = false) ∧
      Fixed (trace a).cut ∧ ¬ Fixed (trace a).state := by
  obtain ⟨n,stable⟩ := (trace a).settles
  have plateau : Plateau (trace a) n := ⟨fun i hi => stable i n hi (Nat.le_refl _)⟩
  have done := missingExit ((trace a).valid n) (alive a n) (noOther a plateau)
  refine ⟨⟨n,fun i hi => ?_⟩,alive a,(trace a).settles,?_⟩
  · dsimp only; rw [plateau.same i hi]; exact done
  · rintro ⟨m,same⟩
    have eq : board a (18*m+2) = board a (18*m) :=
      congrArg (fun x => x.scan 0) (same _ _ (by omega) (by omega))
    have cursor : (board a (18*m+2)).cursor = 1 :=
      (pass (start a m) 2 (by decide)).cursor
    rw [eq,(start a m).cursor] at cursor
    contradiction

theorem real :
    Eventually (fun k => let t := 18*k+pos k
      let word := Word.retired 0 (row k)
      ((trace a).state t).asks a 30 ((trace a).site t) = some word ∧
      (trace a).values t word 30 = 0 ∧ word.value ((trace a).cut t) = 1 ∧
      ExactAt (trace a) (t+18)) := by
  obtain ⟨n,done⟩ := (onlyExit a).1
  refine ⟨n,fun k hk => ⟨(asks a k k 30).2,old a k,?_,?_⟩⟩
  · have live : (((trace a).cut (18*k+pos k)).port 0 (row k)).retired = true :=
      (done (18*k+pos k) (by omega)).retired 0 (row k)
    simp [Word.value,live]
  · rw [show 18*k+pos k+18 = 18*(k+1)+pos k by omega]
    exact new a k

#assert_proof_axioms missingExit
#assert_proof_axioms noOther
#assert_proof_axioms onlyExit
#assert_proof_axioms real
end Rows
end Q1.Progress.Extra
