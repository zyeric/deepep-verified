import ProgressPaths

namespace Q1.Progress

variable {a : Input} {x : World}

/-- No pending instruction, packet or copy is hidden by the terminal cut. -/
theorem World.quiet (v : x.Sound a) (done : Complete a (x.cut a)) (k : Site) :
    ¬ x.waiting a k := by
  have noLess {m n : Nat} (eq : m = n) : ¬ m < n := Nat.not_lt.mpr (Nat.le_of_eq eq.symm)
  cases k with
  | idle => exact id
  | start s t =>
    intro h
    have packed := (of_decide_eq_true (show (x.tx s).joined a s = true from done.joined s)
      t (List.mem_range.mpr h.1)).1
    exact Bool.false_ne_true (h.2.1.symm.trans packed)
  | mark s t d =>
    intro h
    exact h.2.2 ((of_decide_eq_true (show (x.tx s).joined a s = true from done.joined s)
      t (List.mem_range.mpr ((a.mem d s t).mp h.1).1)).2 d h.1)
  | submit d s => exact noLess (done.links d s).2.1
  | deliver d s => exact noLess ((done.links d s).2.2.1.trans (done.links d s).2.1.symm)
  | apply d s => exact noLess (done.links d s).2.2.2.1
  | scan d => exact fun h => Bool.false_ne_true (Eq.trans (Eq.symm h) (done.exited d))
  | run d r => exact fun h => Bool.false_ne_true (h.1.symm.trans (done.retired d r))
  | waitCopy d r =>
    have phase := (N9.ForwarderBatch.reached_invariant (v.endp d r).reached).retired.mp
      (done.retired d r)
    simp [waiting,Forward.waiting,phase]
  | receive d r => exact fun h => noLess (done.windows d r).2.1 h.2
  | finishRead d r =>
    have eq : (x.endp d r).window.done = (x.endp d r).window.tail :=
      (done.windows d r).2.1.trans (done.windows d r).1.symm
    cases copy : (x.endp d r).copying with
    | none => simp [waiting,copy]
    | some n => have := (v.endp d r).receipt _ copy; omega

namespace Drop

def order (a : Input) (ban : Site) (i : Nat) : Site :=
  let k := cycle (roster a) .idle i
  if k = ban then .idle else k

def run (hx : World.Reach a x) (ban : Site) :=
  driveRun hx (fun i => fresh (order a ban i))

/-- One specific site remains pending. Even stronger than weak fairness,
every other site on this instance's finite roster is offered unboundedly. -/
structure Missing (u : Run a) (ban : Site) : Prop where
  pending : ∀ i, (u.state i).waiting a ban
  absent : ∀ i, u.site i ≠ ban
  others : ∀ k ∈ roster a, k ≠ ban → ∀ t, ∃ j, t ≤ j ∧ u.site j = k
  latest : u.Visible

variable {ban : Site} {u : Run a}

theorem Missing.fair (h : Missing u ban) (which : Kind) (other : which ≠ ban.kind) :
    u.FairKind which := by
  intro k eq t wait
  exact h.others k (listed (wait t (Nat.le_refl t))) (fun e => other (e ▸ eq.symm)) t

theorem Missing.unfair (h : Missing u ban) : ¬ u.FairKind ban.kind := by
  intro fair
  obtain ⟨j,_,fire⟩ := fair ban rfl 0 (fun i _ => h.pending i)
  exact h.absent j fire

theorem Missing.stalls (h : Missing u ban) : ∀ i, ¬ Complete a (u.cut i) :=
  fun i done => World.quiet (u.sound i) done ban (h.pending i)

theorem excludeWhen (hx : World.Reach a x) (ban : Site) (p : World → Prop) (on : p x)
    (waiting : ∀ y : World, y.Sound a → p y → y.waiting a ban)
    (persistent : ∀ y : World, y.Sound a → p y →
      ∀ k read, k ≠ ban → p (y.advance a k read)) :
    Missing (run hx ban) ban ∧ ∀ i, p ((run hx ban).state i) := by
  let v := run hx ban
  have live : ban ≠ .idle := by
    rintro rfl
    exact waiting x (World.valid hx) on
  have absent (i) : v.site i ≠ ban := by
    change order a ban i ≠ ban
    unfold order; dsimp only
    split
    · exact Ne.symm live
    · assumption
  have preserved (i) : p (v.state i) := by
    induction i with
    | zero => exact on
    | succ i ih => rw [v.next]; exact persistent _ (v.sound i) ih _ _ (absent i)
  refine ⟨⟨fun i => waiting _ (v.sound i) (preserved i),absent,?_,
    Run.latest (u := v) (fun _ => World.latestValues _ _ _)⟩,preserved⟩
  intro k mem diff t
  obtain ⟨j,hj,hit⟩ := repeats .idle mem t
  refine ⟨j,hj,?_⟩
  change order a ban j = k
  simp [order,hit,diff]

theorem exclude (hx : World.Reach a x) (ban : Site) (on : x.waiting a ban)
    (persistent : ∀ y : World, y.Sound a → y.waiting a ban →
      ∀ k read, k ≠ ban → (y.advance a k read).waiting a ban) :
    Missing (run hx ban) ban :=
  (excludeWhen hx ban (fun y => y.waiting a ban) on (fun _ _ => id) persistent).1

theorem noScan (hx : World.Reach a x) (d : D) (on : x.waiting a (.scan d)) :
    Missing (run hx (.scan d)) (.scan d) := by
  apply exclude hx _ on
  intro y _ pending k _ ne
  simpa only [World.advance,World.waiting,ite_eq_right ne] using pending

theorem noRead (hx : World.Reach a x) (d r) (on : x.waiting a (.finishRead d r)) :
    Missing (run hx (.finishRead d r)) (.finishRead d r) := by
  apply exclude hx _ on
  intro y _ pending k read ne
  have saved : (y.endp d r).copying ≠ none := by
    simp only [World.waiting,Option.isSome_iff_ne_none] at pending; exact pending
  have off : k.port read d r ≠ .finishRead := by
    cases k <;> simp [Site.port] at ne ⊢ <;> first | exact ne | (split <;> simp)
  simp only [World.waiting,World.advance]
  generalize k.port read d r = op at *
  cases op with
  | rest => exact pending
  | run | waitCopy =>
    simp only [Endpoint.tick]; split <;> exact pending
  | receive => simpa [Endpoint.tick,saved] using (show (y.endp d r).copying.isSome = true from pending)
  | finishRead => contradiction

theorem holdRun (d r) (on : x.waiting a (.run d r)) (k read) (ne : k ≠ .run d r) :
    ((x.advance a k read).endp d r).owner = (x.endp d r).owner ∧
    ((x.advance a k read).endp d r).posted = (x.endp d r).posted := by
  have off : ∀ h t, k.port read d r ≠ .run h t := by
    intro h t
    cases k <;> simp [Site.port] at ne ⊢ <;> split <;> simp_all
  simp only [World.advance]
  generalize k.port read d r = op at *
  cases op with
  | rest => exact ⟨rfl,rfl⟩
  | run => exact (off _ _ rfl).elim
  | waitCopy => simp [Endpoint.tick,on.2]
  | receive | finishRead =>
    simp only [Endpoint.tick]; split <;> exact ⟨rfl,rfl⟩

theorem noRun (hx : World.Reach a x) (d r) (on : x.waiting a (.run d r)) :
    Missing (run hx (.run d r)) (.run d r) := by
  apply exclude hx _ on
  intro y _ pending k read ne
  simp only [World.waiting,World.ports,Endpoint.port,(holdRun d r pending k read ne).1]
  exact pending

theorem noWait (hx : World.Reach a x) (d r) (on : x.waiting a (.waitCopy d r)) :
    Missing (run hx (.waitCopy d r)) (.waitCopy d r) := by
  apply exclude hx _ on
  intro y _ pending k read ne
  have off : k.port read d r ≠ .waitCopy := by
    cases k <;> simp [Site.port] at ne ⊢ <;> first | exact ne | (split <;> simp)
  simp only [World.waiting,World.advance]
  simp only [World.waiting] at pending
  generalize k.port read d r = op at *
  cases op with
  | rest => exact pending
  | run => simp [Endpoint.tick,pending]
  | waitCopy => contradiction
  | receive | finishRead =>
    simp only [Endpoint.tick]; split <;> exact pending

theorem noForward (hx : World.Reach a x) (d s) (on : x.waiting a (.deliver d s)) :
    Missing (run hx (.deliver d s)) (.deliver d s) := by
  apply exclude hx _ on
  intro y v pending k read ne
  have off : k.wire read d s ≠ .deliver := by
    cases k <;> simp [Site.wire] at ne ⊢ <;> first | exact ne | (split <;> simp)
  have inc := ((v.wire d s).step (k.wire read d s)).2.sent
  have eq : ((y.wire d s).attempt (a.total d s) (y.ready d s) (k.wire read d s)).published =
      (y.wire d s).published := by
    generalize k.wire read d s = op at *
    cases op with
    | rest => rfl
    | deliver => contradiction
    | submit | apply => simp only [Wire.attempt]; split <;> rfl
  simp only [World.waiting,World.tails,World.advance,Wire.pub_credit,Wire.sent_credit,eq]
  exact Nat.lt_of_lt_of_le pending inc

theorem noReverse (hx : World.Reach a x) (d s) (on : x.waiting a (.apply d s)) :
    Missing (run hx (.apply d s)) (.apply d s) := by
  apply exclude hx _ on
  intro y v pending k read ne
  have off : k.wire read d s ≠ .apply := by
    cases k <;> simp [Site.wire] at ne ⊢ <;> first | exact ne | (split <;> simp)
  have inc := ((v.step k read).grows.link d s).issued
  have eq : ((y.wire d s).attempt (a.total d s) (y.ready d s) (k.wire read d s)).applied =
      (y.wire d s).applied := by
    generalize k.wire read d s = op at *
    cases op with
    | rest => rfl
    | apply => contradiction
    | submit | deliver => simp only [Wire.attempt]; split <;> rfl
  have old : (y.advance a k read).heads s d = y.heads s d := by
    simp only [World.heads,World.advance,Wire.applied_credit,eq]
  simp only [World.waiting,old]
  exact Nat.lt_of_lt_of_le pending inc

/-- Extract the first reverse add in flight from an executable fair driver.
No initial queue or successful complete trace is supplied by the caller. -/
theorem unpaid (d s) (big : 4 < a.total d s) :
    ∃ y, World.Reach a y ∧ y.heads s d = 0 ∧ y.waiting a (.apply d s) := by
  let u := roundRun (a := a) .initial
  obtain ⟨t,done⟩ := (fairFrom (a := a) .initial).terminates
  apply Classical.byContradiction
  intro never
  have zero (i) : (u.state i).heads s d = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have quiet : ¬ (u.state i).waiting a (.apply d s) :=
        fun on => never ⟨_,u.reached i,ih,on⟩
      have h := ((u.sound i).wire d s).grants
      have eq := Nat.le_antisymm h.bound (Nat.le_of_not_gt quiet)
      rw [← eq] at h
      rw [u.next]
      simp only [World.heads,World.advance,Wire.applied_credit]
      change ((u.state i).wire d s).applied = 0 at ih
      cases (u.site i).wire (u.values i) d s with
      | rest => exact ih
      | apply => simp [Wire.attempt,h.drained,ih]
      | deliver | submit => simp only [Wire.attempt]; split <;> exact ih
  have b : a.total d s ≤ (u.state t).heads s d + 4 :=
    ((done t (Nat.le_refl t)).links d s).2.2.2.2
  rw [zero] at b
  exact Nat.not_lt_of_ge b big

#assert_proof_axioms unpaid
#assert_proof_axioms noWait
#assert_proof_axioms noReverse
#assert_proof_axioms noForward
#assert_proof_axioms noRead
#assert_proof_axioms noScan
#assert_proof_axioms noRun
#assert_proof_axioms Missing.stalls
#assert_proof_axioms Missing.unfair
#assert_proof_axioms Missing.fair
end Drop
end Q1.Progress
