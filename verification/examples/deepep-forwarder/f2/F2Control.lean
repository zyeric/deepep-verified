import F2Prefix

/-! Small consumer interface. No event graph, chronological log,
admission witness, fairness or terminal condition is required. -/
namespace ForwardCredit

variable {n : Nat} {g : Spec n} {s t : State n} {op : Action n}

/-- Scalar projection of one finite-prefix cut, indexed by reader. -/
structure Control (g : Spec n) (s : State n) : Prop where
  acquired : ∀ w, s.observed w ≤ s.applied
  applied : s.applied ≤ s.issued
  issued : ∀ r, s.issued ≤ s.book.cell.reported r
  reported : ∀ r, s.book.cell.reported r ≤ s.book.done r
  safe : ∀ r, s.book.done r = (s.atRow g r).safe
  inspected : ∀ r, s.book.done r ≤ (s.lane r).inspectedPrefix g.key.source
  supplied : ∀ r, (s.lane r).inspectedPrefix g.key.source ≤ s.published
  posted : s.published ≤ s.ready
  limit : s.ready ≤ g.count
  capacity : s.ready ≤ s.applied + g.cap
  installed : ∀ i, i < s.ready → s.installed i = true
  stored : ∀ r, s.book.cell.reported r = (s.lane r).rdmaHead g.key.source
  retired : ∀ r, s.book.cell.retired r = true → s.book.cell.reported r = g.count ∧
    s.book.done r = g.count
  stopped : s.book.cell.stopped = true → ∀ r, s.book.cell.reported r = g.count ∧
    s.book.done r = g.count

theorem control (valid : Valid g) (run : Reached g s) : Control g s := by
  have inv := invariant valid run
  have endAt : ∀ r, s.book.cell.reported r = g.count → s.book.cell.reported r = g.count ∧
      s.book.done r = g.count := by
    intro r eq
    obtain ⟨_,_,lo,mid,hi,pub,total,_⟩ := inv.bounds r
    exact ⟨eq,(inv.aligned r).done.trans (by have := (inv.aligned r).report; omega)⟩
  refine ⟨inv.cached,inv.delivering,inv.sound.headBound,?_,fun r => (inv.aligned r).done,?_,?_,
    inv.posted,inv.total,inv.capacity,inv.continuous,fun r =>
      (inv.aligned r).report.trans (fields _ _).1,
    fun r bit => endAt r (inv.sound.retiredAtEnd r bit),
    fun stop r => endAt r (inv.sound.exitAtEnd stop r)⟩
  · intro r
    rw [(inv.aligned r).report,(inv.aligned r).done]
    exact (inv.bounds r).2.2.1
  · intro r
    rw [(inv.aligned r).done,←(fields _ _).2.2]
    exact (inv.bounds r).2.2.2.1
  · intro r
    rw [←(fields _ _).2.2]
    exact (inv.bounds r).2.2.2.2.1

theorem monotoneControl (valid : Valid g) (run : Reached g s) (edge : Step g s op t) :
    s.applied ≤ t.applied ∧ s.issued ≤ t.issued ∧ s.ready ≤ t.ready ∧
    s.published ≤ t.published ∧ s.now + 1 = t.now ∧
    ∀ r, s.book.cell.reported r ≤ t.book.cell.reported r ∧ s.book.done r ≤ t.book.done r ∧
      (s.book.cell.retired r = true → t.book.cell.retired r = true) := by
  have inv := invariant valid run
  cases edge with
  | @reader i e u step load =>
    have mapped := (inv.row valid step load).1
    have aligned := inv.aligned i
    have same : (s.forward g i u).issued = s.issued := by
      unfold State.issued State.forward
      cases delta _ _ <;> rfl
    refine ⟨Nat.le_refl _,Nat.le_of_eq same.symm,Nat.le_refl _,Nat.le_refl _,rfl,?_⟩
    intro r
    by_cases eq : r = i
    · subst r
      change s.book.cell.reported i ≤ (s.forward g i u).book.cell.reported i ∧
        s.book.done i ≤ (s.forward g i u).book.done i ∧
        (s.book.cell.retired i = true → (s.forward g i u).book.cell.retired i = true)
      rw [aligned.report,aligned.done,aligned.retired,mapped.report,mapped.done,mapped.retired]
      have h : Change (g.lane i) g.key.source (s.atRow g i) e (view g.key.source u) :=
        project (valid.well i) (inv.localRun i) step _
      generalize s.atRow g i = v at *
      generalize view g.key.source u = z at *
      cases h <;> simp <;> omega
    · simp only [State.forward]
      cases delta _ _ <;> simp [update,eq]
  | coord scan =>
    obtain ⟨_,mono,rep,ret,done,_⟩ := scan_update valid scan inv.sound
    refine ⟨Nat.le_refl _,mono,Nat.le_refl _,Nat.le_refl _,rfl,?_⟩
    simp [rep,ret,done]
  | applyCredit => simp [State.arrive,State.issued]
  | post le _ => simp [State.issued,le]
  | _ => simp [State.issued]

#assert_proof_axioms control
#assert_proof_axioms monotoneControl
end ForwardCredit
