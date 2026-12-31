import ProgressFair

namespace Q1.Progress
open CommVerify

def fresh (k : Site) : Attempt := ⟨k,fun _ => none⟩

/-- No choice of a successful execution enters the reachability predicate.
The driver accepts arbitrary schedules, including constant failed polls. -/
def drive (a : Input) (x : World) (schedule : Nat → Attempt) : Nat → World
  | 0 => x
  | i+1 =>
    let y := drive a x schedule i
    y.advance a (schedule i).site (y.values a (schedule i))

def driveRun {a : Input} {x : World} (hx : World.Reach a x) (schedule : Nat → Attempt) : Run a where
  state := drive a x schedule
  offer := schedule
  origin := hx
  step _ := rfl

def roster (a : Input) : List Site :=
  let jobs := (List.finRange 2).flatMap fun s => (List.range (a.count s)).flatMap fun t =>
    [Site.start s t,Site.mark s t 0,Site.mark s t 1]
  let dest := (List.finRange 2).flatMap fun d =>
    [Site.scan d] ++ ((List.finRange 2).flatMap fun s =>
      [Site.submit d s,Site.deliver d s,Site.apply d s]) ++
    ((List.finRange 8).flatMap fun r =>
      [Site.run d r,Site.waitCopy d r,Site.receive d r,Site.finishRead d r])
  jobs ++ dest

theorem listed {a : Input} {x : World} {k : Site} (waiting : x.waiting a k) :
    k ∈ roster a := by
  cases k with
  | start s t => simp [roster,waiting.1]
  | mark s t d =>
    have valid := ((a.mem d s t).mp waiting.1).1
    rcases two d with rfl | rfl <;> simp [roster,valid]
  | idle => exact waiting.elim
  | submit | deliver | apply | scan | run | waitCopy | receive | finishRead =>
    simp [roster]

def cycle {α : Type} (items : List α) (fallback : α) (t : Nat) :=
  (items[t % items.length]?).getD fallback

theorem repeats {α : Type} [DecidableEq α] {items : List α} {k : α}
    (fallback : α) (member : k ∈ items) (t : Nat) :
    ∃ j, t ≤ j ∧ cycle items fallback j = k := by
  have idx := List.idxOf_lt_length_of_mem member
  refine ⟨items.idxOf k + items.length * t,?_,?_⟩
  · have := Nat.le_mul_of_pos_left t (by omega : 0 < items.length)
    omega
  · simp [cycle,Nat.mod_eq_of_lt idx,List.getElem?_eq_getElem idx,List.getElem_idxOf idx]

variable {a : Input} {x : World}

theorem Run.latest {u : Run a} (exactRead : ∀ i, u.values i = current (u.cut i)) : u.Visible :=
  fun _ _ _ => ⟨0,fun i _ _ => congrFun (congrFun (exactRead i) _) _⟩

theorem roundFair (hx : World.Reach a x) (order : Nat → Site)
    (covers : ∀ k ∈ roster a, ∀ t, ∃ j, t ≤ j ∧ order j = k) :
    (driveRun hx (fun i => fresh (order i))).Fair := by
  let u := driveRun hx (fun i => fresh (order i))
  have fair (w) : u.FairKind w := by
    intro k _ t active
    exact covers k (listed (active t (Nat.le_refl _))) t
  exact ⟨fair _,Run.latest (u := u) (fun i => World.latestValues _ _ _),fair _,fair _⟩

def roundRun (hx : World.Reach a x) : Run a :=
  driveRun hx (fun i => fresh (cycle (roster a) .idle i))

theorem fairFrom (hx : World.Reach a x) : (roundRun hx).Fair :=
  roundFair hx _ (fun _ member => repeats _ member)

theorem Run.path (u : Run a) (i) :
    replay (World.tick a) ((List.range i).map u.offer) (u.state 0) = some (u.state i) := by
  have append (xs : List Attempt) (o : Attempt) (w z : World)
      (history : replay (World.tick a) xs w = some z) :
      replay (World.tick a) (xs ++ [o]) w = World.tick a o z := by
    induction xs generalizing w with
    | nil =>
      have same := Option.some.inj history
      subst z; rfl
    | cons first rest ih =>
      simp only [replay,List.cons_append,World.tick,Option.bind_some] at history ⊢
      exact ih _ history
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,append _ _ _ _ ih]
    exact u.step i

/-- One state-changing attempt exists. It need not increase a published
counter (it can be a CAS, a saved flag, etc.). -/
theorem executable (hx : World.Reach a x) (openWork : ¬ Complete a (x.cut a)) :
    ∃ k y, World.tick a (fresh k) x = some y ∧ x ≠ y := by
  apply Classical.byContradiction
  intro stuck
  let u := roundRun hx
  have fixed (i) : u.state i = x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := u.step i
      rw [ih] at e
      exact Eq.symm (Classical.byContradiction fun ne => stuck ⟨_,_,e,ne⟩)
  obtain ⟨i,hi⟩ := (fairFrom hx).terminates
  have finished : Complete a ((u.state i).cut a) := hi i (Nat.le_refl _)
  rw [fixed i] at finished
  exact openWork finished

theorem Grows.refl (q : Cut) : Grows q q := by
  refine ⟨fun _ => id,fun _ _ => ?_,fun _ _ => ?_,fun _ => id⟩
  · constructor <;> exact Nat.le_refl _
  · exact ⟨fun _ => Nat.le_refl _,Nat.le_refl _,id,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Grows.trans {x y z : Cut} (a : Grows x y) (b : Grows y z) : Grows x z := by
  refine ⟨fun s e => b.joined s (a.joined s e),?_,?_,fun d e => b.exited d (a.exited d e)⟩
  · intro d s
    have h := a.link d s
    have k := b.link d s
    exact ⟨Nat.le_trans h.ready k.ready,Nat.le_trans h.sent k.sent,
      Nat.le_trans h.published k.published,Nat.le_trans h.issued k.issued,
      Nat.le_trans h.applied k.applied⟩
  · intro d r
    have h := a.port d r
    have k := b.port d r
    exact ⟨fun s => Nat.le_trans (h.report s) (k.report s),Nat.le_trans h.posted k.posted,
      fun e => k.retired (h.retired e),Nat.le_trans h.tail k.tail,Nat.le_trans h.done k.done,
      Nat.le_trans h.head k.head⟩

theorem Run.grows (u : Run a) {i j} (le : i ≤ j) : Grows (u.cut i) (u.cut j) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (u.mono _)

/-- A finite continuation under an explicit, input-derived round robin.
The steps replay from the given prefix with all partially executed work intact. -/
theorem completionFrom (hx : World.Reach a x) :
    ∃ offers y, replay (World.tick a) offers x = some y ∧ World.Reach a y ∧
      Grows (x.cut a) (y.cut a) ∧ Complete a (y.cut a) := by
  let u := roundRun hx
  obtain ⟨i,h⟩ := (fairFrom hx).terminates
  exact ⟨_,_,u.path i,u.reached i,u.grows (Nat.zero_le i),h i (Nat.le_refl _)⟩

theorem Run.firstChange (u : Run a) (i) (different : u.cut i ≠ u.cut 0) :
    ∃ k, 0 < k ∧ (∀ j, j < k → u.cut j = u.cut 0) ∧
      Grows (u.cut 0) (u.cut k) ∧ u.cut k ≠ u.cut 0 ∧
      replay (World.tick a) ((List.range k).map u.offer) (u.state 0) = some (u.state k) := by
  have least (t) (ne : u.cut t ≠ u.cut 0) :
      ∃ k, u.cut k ≠ u.cut 0 ∧ ∀ j, j < k → u.cut j = u.cut 0 := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases already : ∃ j, j < t ∧ u.cut j ≠ u.cut 0
      · obtain ⟨j,early,diff⟩ := already
        exact ih j early diff
      · exact ⟨t,ne,fun j hj => Classical.byContradiction fun d => already ⟨j,hj,d⟩⟩
  obtain ⟨k,diff,before⟩ := least i different
  exact ⟨k,Nat.pos_of_ne_zero (by rintro rfl; exact diff rfl),before,
    u.grows (Nat.zero_le k),diff,u.path k⟩

/-- A first strict change in the effective counters. Failed CAS, empty
scans, cache changes and poll rotation alone cannot satisfy this claim. -/
theorem productive (hx : World.Reach a x) (openWork : ¬ Complete a (x.cut a)) :
    ∃ i, 0 < i ∧ (∀ j, j < i → (roundRun hx).cut j = x.cut a) ∧
      Grows (x.cut a) ((roundRun hx).cut i) ∧ (roundRun hx).cut i ≠ x.cut a ∧
      replay (World.tick a) ((List.range i).map (roundRun hx).offer) x =
        some ((roundRun hx).state i) := by
  let u := roundRun hx
  obtain ⟨i,h⟩ := (fairFrom hx).terminates
  have different : u.cut i ≠ x.cut a := fun eq => openWork (eq ▸ h i (Nat.le_refl _))
  exact u.firstChange i different

/-- A roster restricted to one work item, with a local filler for every
unused slot. The schedule depends on the input and group, never the result. -/
def Work.filler : Work → Site
  | .pack s => .start s 0
  | .send d s => .submit d s
  | .deliver d s => .deliver d s
  | .apply d s => .apply d s
  | .issue d _ | .exit d => .scan d
  | .forward d r | .post d r | .retire d r => .run d r
  | .consume d r => .receive d r

def focus (a : Input) (k : Work) (i : Nat) :=
  let site := cycle (roster a) .idle i
  if k.uses site then site else k.filler

def focused (hx : World.Reach a x) (k : Work) :=
  driveRun hx (fun i => fresh (focus a k i))

theorem focuses (hx : World.Reach a x) (k : Work) :
    (∀ i, k.uses ((focused hx k).site i) = true) ∧ (focused hx k).Schedules k ∧
    (focused hx k).Visible := by
  refine ⟨?_,?_,Run.latest (u := focused hx k) (fun _ => World.latestValues _ _ _)⟩
  · intro i
    change k.uses (focus a k i) = true
    unfold focus; dsimp only
    split
    · assumption
    · cases k <;> simp [Work.uses,Work.filler]
  · intro site ok t waiting
    obtain ⟨j,hj,hit⟩ := repeats .idle (listed (waiting t (Nat.le_refl _))) t
    refine ⟨j,hj,?_⟩
    change focus a k j = site
    simp [focus,hit,ok]

/-- A finite service path for each of the ten guards, from the actual
prefix. Only the relevant sites are attempted, even before the first
observable change. It may change a different column at the same scanner. -/
theorem localPath (hx : World.Reach a x) (k : Work) (enabled : Ready a (x.cut a) k) :
    ∃ i, 0 < i ∧ (∀ j, j < i → k.uses ((focused hx k).site j) = true ∧
        (focused hx k).cut j = x.cut a) ∧
      Grows (x.cut a) ((focused hx k).cut i) ∧ (focused hx k).cut i ≠ x.cut a ∧
      replay (World.tick a) ((List.range i).map (focused hx k).offer) x =
        some ((focused hx k).state i) := by
  obtain ⟨onlyHere,schedule,visible⟩ := focuses hx k
  obtain ⟨t,_,diff⟩ := Run.localChange k 0 schedule visible enabled
  obtain ⟨i,pos,prior,h⟩ := (focused hx k).firstChange t (Ne.symm diff)
  exact ⟨i,pos,fun j hj => ⟨onlyHere j,prior _ hj⟩,h⟩

#assert_proof_axioms localPath
#assert_proof_axioms fairFrom
#assert_proof_axioms executable
#assert_proof_axioms productive
#assert_proof_axioms completionFrom
end Q1.Progress
