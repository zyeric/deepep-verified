import ProgressEndpoint
import ProgressScanFair

namespace Q1.Progress.Forward
open N9.ForwarderBatch

/-- Possible local states in a suffix with a fixed port and published
tails. A local instruction with current samples stays in this set.
Run.Suffix.ownerOrbit derives this closure from scheduled attempts. -/
structure Orbit (a : Input) (d : D) (r : R) (p : Port) (pub : S → Nat) (P : State → Prop) : Prop where
  member : ∃ x, P x
  valid : ∀ x, P x → Reached (a.cfg d r) x
  healthy : ∀ x, P x → x.cacheHealthy
  recorded : ∀ x, P x → x.rdmaHead = p.report
  current : ∀ x, P x → x.nvlPublished = p.tail
  retired : ∀ x, P x → x.retiredBit = p.retired
  pending : ∀ x, P x → (x.phase = .publish ↔ p.postedInputs < p.seen)
  bounded : ∀ s, pub s ≤ a.total d s
  next : ∀ x, P x → P (step (a.cfg d r) x p.head pub)

namespace Orbit
variable {a : Input} {d : D} {r : R} {p : Port} {pub : S → Nat} {P : State → Prop}
  (o : Orbit a d r p pub P)
include o

theorem posted : ¬ p.postedInputs < p.seen := by
  obtain ⟨x,h⟩ := o.member
  intro lag
  have phase := (o.pending _ h).mpr lag
  have bad := (o.pending _ (o.next _ h)).mpr lag
  simp [step,phase] at bad

/-- A route branch ends at another loop cursor. The wait is a separate
instruction and clipping can only decrease the remaining loop distance. -/
theorem route {x b} (m : P x) (phase : x.phase = .route b) :
    ∃ y c, P y ∧ y.phase = .loop c ∧ c.ordinal = b.ordinal + 1 ∧ c.limit ≤ b.limit := by
  have h := o.next _ m
  have bound : BatchBounds x b 1 :=
    by simpa [State.batchBounds,phase] using (reached_invariant (o.valid _ m)).bounds
  cases hit : (a.cfg d r).routed b.source b.ordinal with
  | false =>
    simp [step,phase,hit] at h
    exact ⟨_,b.next,h,rfl,rfl,Nat.le_refl _⟩
  | true =>
    simp [step,phase,hit] at h
    have g := o.next _ h
    simp only [step,State.selected] at g
    refine ⟨_,(b.select (a.cfg d r)).next,g,rfl,rfl,?_⟩
    simp only [Batch.next,Batch.select,source_clip_one]
    have := bound.cursor
    split <;> omega

theorem noLoop {x b} (m : P x) (phase : x.phase = .loop b) : False := by
  suffices aux : ∀ budget : Nat, ∀ {y c}, P y → y.phase = .loop c →
      c.limit ≤ c.ordinal + budget → False by
    exact aux b.limit m phase (by omega)
  intro budget
  induction budget using Nat.strongRecOn with
  | ind n ih =>
    intro y c active loop fuel
    have h := o.next _ active
    by_cases inside : c.ordinal < c.limit
    · simp [step,loop,inside] at h
      obtain ⟨z,l,fired,again,more,smaller⟩ := o.route h (b := c) rfl
      exact ih (l.limit - l.ordinal) (by omega) fired again (by omega)
    · simp [step,loop,inside] at h
      exact o.posted ((o.pending _ h).mp rfl)

theorem noRoute {x b} (m : P x) (phase : x.phase = .route b) : False := by
  obtain ⟨_,_,later,loop,_,_⟩ := o.route m phase
  exact o.noLoop later loop

theorem noWait {x b} (m : P x) (phase : x.phase = .waitCopy b) : False := by
  have h := o.next _ m
  simp only [step,phase] at h
  exact o.noLoop h (b := b.next) rfl

theorem pollMiss {x} (m : P x) (phase : x.phase = .poll) :
    ¬ x.pollReady (poll x pub) := by
  intro yes
  have h := o.next _ m
  simp only [step,phase,State.polled,yes,ite_true] at h
  exact o.noLoop h (b := ⟨_,_,_,_⟩) rfl

theorem noCandidate {x} (m : P x) (phase : x.phase = .poll)
    (lag : p.report x.candidate < pub x.candidate) : False := by
  have h := (o.recorded _ m)
  have rem := (remaining_pos_iff (o.valid _ m) (a.formed d r) x.candidate).mpr (by
    rw [Input.size]
    simpa [State.inspectedPrefix,phase,h] using Nat.lt_of_lt_of_le lag (o.bounded _))
  apply o.pollMiss m phase
  refine ⟨rem,?_⟩
  unfold poll
  split
  · change x.rdmaHead x.candidate < pub x.candidate
    rwa [h]
  · rename_i no
    exact Nat.lt_of_le_of_ne (o.healthy _ m _) (fun equal => no ⟨rem,equal⟩)

/-- A miss rotates the two-source poll. We use the local publication
prefix at the stable cut, never the final input size as a poll response. -/
theorem noPoll {x} (m : P x) (phase : x.phase = .poll)
    (s : S) (lag : p.report s < pub s) : False := by
  by_cases here : s = x.candidate
  · exact o.noCandidate m phase (by rwa [← here])
  have h := o.next _ m
  simp only [step,phase] at h
  have rotated (i j : S) : j ≠ i → Fin.ofNat 2 (i.val + program.sourceAdvance) = j :=
    by decide +revert
  have again : (x.polled (poll x pub)).phase = .poll := by
    simp [State.polled,o.pollMiss m phase]
  have same : (x.polled (poll x pub)).candidate = s := rotated x.candidate s here
  exact o.noCandidate h again (by rwa [same])

theorem noRoom {x} (m : P x) (phase : x.phase = .nvlRoom)
    (space : p.room) (s : S) (lag : p.report s < pub s) : False := by
  have next := o.next _ m
  by_cases room : x.hasNvlRoom (a.cfg d r)
  · simp only [step,phase,room,ite_true] at next
    exact o.noPoll next rfl s lag
  · simp only [step,phase,ite_eq_right room] at next
    have tail : x.nvlTail = x.nvlPublished := by
      simpa [phase] using (reached_nvl_bounds (o.valid _ m) (a.formed d r).2.1).2
    have grants : ({x with nvlHead := p.head} : State).hasNvlRoom (a.cfg d r) := by
      change x.nvlTail + 2 ≤ 4 + p.head
      rw [tail,o.current _ m]
      exact space
    have later := o.next _ next
    apply o.noPoll later _ s lag
    simp only [step]
    split
    · rfl
    · rename_i blocked
      exact (blocked grants).elim

theorem outerOrPoll (live : p.retired = false) :
    (∃ x, P x ∧ x.phase = .nvlRoom) ∨ (∃ x, P x ∧ x.phase = .poll) := by
  obtain ⟨x,m⟩ := o.member
  cases phase : x.phase with
  | outer =>
    have next := o.next _ m
    by_cases more : x.hasPending
    · simp only [step,phase,more,ite_true] at next
      exact .inl ⟨_,next,rfl⟩
    · have e := (o.retired _ next).trans live
      simp [step,phase,more] at e
  | nvlRoom => exact .inl ⟨x,m,phase⟩
  | poll => exact .inr ⟨x,m,phase⟩
  | loop => exact (o.noLoop m phase).elim
  | route => exact (o.noRoute m phase).elim
  | waitCopy => exact (o.noWait m phase).elim
  | publish => exact (o.posted ((o.pending _ m).mp phase)).elim
  | retired =>
    have f := (reached_invariant (o.valid _ m)).retired.mpr phase
    exact (Bool.false_ne_true (((o.retired _ m).trans live).symm.trans f)).elim

theorem caught (space : p.room) (s : S) (lag : p.report s < pub s) : False := by
  have live : p.retired = false := by
    cases e : p.retired with
    | false => rfl
    | true =>
      obtain ⟨x,m⟩ := o.member
      have h := (Forward.retired (o.valid _ m) ((o.retired _ m).trans e)).2 s
      rw [o.recorded _ m] at h
      have := o.bounded s
      omega
  rcases o.outerOrPoll live with ⟨x,m,phase⟩ | ⟨x,m,phase⟩
  · exact o.noRoom m phase space s lag
  · exact o.noPoll m phase s lag

theorem endReader (live : p.retired = false) (done : ∀ s, p.report s = a.total d s) :
    False := by
  have pending : ∃ x, P x ∧ (x.phase = .nvlRoom ∨ x.phase = .poll) := by
    rcases o.outerOrPoll live with ⟨x,m,h⟩ | ⟨x,m,h⟩
    · exact ⟨x,m,.inl h⟩
    · exact ⟨x,m,.inr h⟩
  obtain ⟨x,m,phase⟩ := pending
  obtain ⟨s,rem⟩ := pending_before_batch (o.valid _ m) phase
  have short := (remaining_pos_iff (o.valid _ m) (a.formed d r) s).mp rem
  rcases phase with h | h <;>
    simp [State.inspectedPrefix,h,o.recorded _ m,done] at short

#assert_proof_axioms posted
#assert_proof_axioms caught
#assert_proof_axioms endReader
end Orbit
end Q1.Progress.Forward
