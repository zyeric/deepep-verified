import F2Cache

/-! A downstream finite-prefix consumer. No fair suffix, source assignment
or future credit is given. All continuations use the original Step. -/
namespace InFlight
open ForwardCredit CommVerify CommVerify.Readers
variable {n : Nat} {g : Spec n} {a s t u : State n} {xs ys : List (Frame n)}
  {op : Action n} {i : Nat}

abbrev Segment (g : Spec n) (s t : State n) (xs : List (Frame n)) :=
  Reuse.Trace (Step g) s t xs

theorem join (left : Segment g a s xs) (right : Segment g s t ys) :
    Segment g a t (xs ++ ys) := by
  induction right with
  | initial => simpa
  | append _ step ih =>
    rw [←List.append_assoc]
    exact ih.append step

theorem reached (run : Reached g s) (seg : Segment g s t xs) : Reached g t := by
  induction seg with
  | initial => exact run
  | append _ step ih => exact ih.step ⟨_,step⟩

/-- A reader may advance. An arbitrarily long scan may include even
nonadvancing closes. Only an advancing close changes issued. -/
def Quiet (f : Frame n) := f.action = .coord .close → ¬ f.before.issued < f.after.issued
def NoIncrease (xs : List (Frame n)) := ∀ f ∈ xs, Quiet f

theorem stable (valid : Valid g) (run : Reached g s) (step : Step g s op t)
    (quiet : Quiet ⟨s,op,t⟩) : t.issued = s.issued := by
  have mono := (monotoneControl valid run step).2.1
  cases step with
  | reader =>
    unfold State.issued State.forward
    cases delta _ _ <;> rfl
  | @coord p h scan =>
    cases p
    case close => exact Nat.le_antisymm (Nat.le_of_not_gt (quiet rfl)) mono
    all_goals
      simp only [Scan,Poll.action,History.tick] at scan
      split at scan
      · obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
        simp only [Credit.coordinate] at edge
        repeat first | split at edge | contradiction
        all_goals cases edge <;> rfl
      · contradiction
  | _ => rfl

theorem held (valid : Valid g) (run : Reached g s) (seg : Segment g s t xs)
    (same : NoIncrease xs) : t.issued = s.issued := by
  induction seg with
  | initial => rfl
  | append path step ih =>
    exact (stable valid (reached run path) step (same _ (by simp))).trans
      (ih (fun f h => same f (by simp [h])))

def Applied (xs : List (Frame n)) := ∀ f ∈ xs, ∃ x, f.action = .applyCredit x

theorem Applied.quiet (done : Applied xs) : NoIncrease xs := by
  intro f mem close
  obtain ⟨_,app⟩ := done f mem
  rw [app] at close
  contradiction

theorem unchanged (seg : Segment g s t xs) (done : Applied xs) :
    t.issued = s.issued ∧ t.installed = s.installed ∧ t.lane = s.lane ∧
    t.published = s.published ∧ t.ready = s.ready ∧ t.cache = s.cache ∧ t.book = s.book := by
  induction seg with
  | initial => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @append a b _ op _ step ih =>
    obtain ⟨x,eq⟩ := done ⟨a,op,b⟩ (by simp)
    change op = .applyCredit x at eq
    subst op
    cases step
    exact ih (fun f h => done f (by simp [h]))

/-- One legal finite schedule drains exactly the outstanding positive
deltas. The number of applications is bounded by the unpaid amount. -/
theorem drain (valid : Valid g) (run : Reached g s) :
    ∃ t xs, Segment g s t xs ∧ Applied xs ∧
      t.applied = s.issued ∧ xs.length ≤ s.issued - s.applied := by
  suffices ∀ fuel : Nat, ∀ v : State n, Reached g v → v.issued - v.applied ≤ fuel →
      ∃ t xs, Segment g v t xs ∧ Applied xs ∧ t.applied = v.issued ∧
        xs.length ≤ v.issued - v.applied from this _ s run (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro v h small
    have bound := (control valid h).applied
    exact ⟨v,[],.initial,by simp [Applied],by omega,Nat.zero_le _⟩
  | succ k ih =>
    intro v h small
    have bound := (control valid h).applied
    by_cases full : v.applied = v.issued
    · exact ⟨v,[],.initial,by simp [Applied],full,Nat.zero_le _⟩
    obtain ⟨x,u,step,inc,_,stable⟩ := canApply valid h (by omega)
    obtain ⟨t,tail,steps,updates,paid,len⟩ := ih u (h.step ⟨_,step⟩) (by omega)
    have head : Segment g v u [⟨v,.applyCredit x,u⟩] := Reuse.Trace.append .initial step
    refine ⟨t,_,join head steps,?_,paid.trans stable,?_⟩
    · intro f mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨x,rfl⟩
      exact updates f rest
    simp only [List.length_append,List.length_singleton]
    omega

theorem outstanding (valid : Valid g) (run : Reached g s) : s.issued - s.applied ≤ g.cap := by
  have h := control valid run
  let r : Fin n := ⟨0,valid.readers⟩
  have bound := Nat.le_trans (h.issued r) (Nat.le_trans (h.reported r)
    (Nat.le_trans (h.inspected r) (Nat.le_trans (h.supplied r) (Nat.le_trans h.posted h.capacity))))
  omega

#assert_proof_axioms held
#assert_proof_axioms drain
#assert_proof_axioms outstanding
end InFlight
