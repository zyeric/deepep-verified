import ForwarderBatchReports

namespace N9.ForwarderBatch

open CommVerify.Readers.Reuse (Trace)

/-- A second use of the original labeled relation, with an arbitrary start. -/
abbrev Continuation (cfg : Inputs) :=
  fun start final frames => Trace (Step cfg) start final frames

theorem Continuation.reached {cfg : Inputs} {start final : State} {frames : List Frame}
    (trace : Continuation cfg start final frames) (startReached : Reached cfg start) :
    Reached cfg final :=
  CommVerify.Reachable.invariant trace.reachable startReached
    (fun edge reached => reached.step edge)

theorem Continuation.extend {cfg : Inputs} {start final : State} {prior suffix : List Frame}
    (trace : Continuation cfg start final suffix) (run : Run cfg start prior) :
    Run cfg final (prior ++ suffix) := by
  induction trace with
  | initial => simpa using run
  | append _ edge ih => simpa [List.append_assoc] using ih.append edge

/-- The cached acquire word is at least the locally committed prefix in each column. -/
def State.cacheHealthy (s : State) : Prop :=
  ∀ src, s.rdmaHead src ≤ s.rdmaTail src

def Event.nonRegressive (s : State) : Event → Prop
  | .pollSource src (some tail) => s.rdmaTail src ≤ tail
  | _ => True

theorem healthy_initial (cfg : Inputs) : (initial cfg).cacheHealthy := by
  intro src
  simp [initial]

/-- An acquired value is the only tail update. A report uses the checked
batch bound, including after clipping. -/
theorem cache_column_step {cfg : Inputs} {s t : State} {event : Event}
    (inv : Invariant cfg s) (edge : Step cfg s event t) (src : Source)
    (before : s.rdmaHead src ≤ s.rdmaTail src)
    (sampled : ∀ tail, event = .pollSource src (some tail) → s.rdmaTail src ≤ tail) :
    t.rdmaHead src ≤ t.rdmaTail src := by
  cases edge with
  | @poll sample _ _ =>
    by_cases selected : src = s.candidate
    · subst src
      cases sample with
      | none => simpa [State.polled, State.polledTail] using before
      | some tail =>
        simpa [State.polled, State.polledTail] using Nat.le_trans before (sampled tail rfl)
    · simpa [State.polled, selected] using before
  | @report b phase _ =>
    by_cases selected : src = b.source
    · subst src
      have bounded : BatchBounds s b 0 := by
        simpa [State.batchBounds, phase] using inv.bounds
      simpa [State.reported] using bounded.fromTail
    · simpa [State.reported, selected] using before
  | outer | readNvlHead | room | inspect | skip | copy | waited | publish | retire =>
    exact before

theorem healthy_step {cfg : Inputs} {s t : State} {event : Event}
    (inv : Invariant cfg s) (edge : Step cfg s event t)
    (before : s.cacheHealthy) (sampled : event.nonRegressive s) : t.cacheHealthy := by
  intro src
  refine cache_column_step inv edge src (before src) ?_
  intro tail action
  simpa [action, Event.nonRegressive] using sampled

theorem head_step_le {cfg : Inputs} {s t : State} {event : Event}
    (inv : Invariant cfg s) (edge : Step cfg s event t) (src : Source) :
    s.rdmaHead src ≤ t.rdmaHead src := by
  cases edge with
  | @report b phase _ =>
    by_cases selected : src = b.source
    · subst src
      have bounded : BatchBounds s b 0 := by
        simpa [State.batchBounds, phase] using inv.bounds
      simpa [State.reported] using Nat.le_of_lt bounded.positive
    · simp [State.reported, selected]
  | outer | readNvlHead | room | poll | inspect | skip | copy | waited | publish | retire =>
    exact Nat.le_refl _

private theorem regressed_not_active {s : State} {b : Batch} {width : Nat} {src : Source}
    (bounded : BatchBounds s b width) (regressed : s.rdmaTail src < s.rdmaHead src) :
    src ≠ b.source := by
  rintro rfl
  have := bounded.positive
  have := bounded.fromTail
  omega

/-- Equality-only reads and the strict selection test freeze a regressed
column. Even successful steps of the other column leave it frozen. -/
theorem regressed_column_frozen {cfg : Inputs} {s t : State} {event : Event}
    (inv : Invariant cfg s) (edge : Step cfg s event t) (src : Source)
    (regressed : s.rdmaTail src < s.rdmaHead src) :
    t.rdmaTail src = s.rdmaTail src ∧ t.rdmaHead src = s.rdmaHead src ∧
      t.remaining src = s.remaining src := by
  cases edge with
  | @poll sample _ admitted =>
    refine ⟨?_, rfl, rfl⟩
    by_cases selected : src = s.candidate
    · subst src
      cases sample with
      | none => simp [State.polled, State.polledTail]
      | some tail =>
        have equal : s.rdmaHead s.candidate = s.rdmaTail s.candidate := admitted.1.2
        omega
    · simp [State.polled, selected]
  | @inspect b phase _ =>
    have bounded : BatchBounds s b 0 := by
      simpa [State.batchBounds, phase] using inv.bounds
    simp [State.inspected, regressed_not_active bounded regressed]
  | @report b phase _ =>
    have bounded : BatchBounds s b 0 := by
      simpa [State.batchBounds, phase] using inv.bounds
    simp [State.reported, regressed_not_active bounded regressed]
  | outer | readNvlHead | room | skip | copy | waited | publish | retire =>
    exact ⟨rfl, rfl, rfl⟩

/-- Only a read made with positive remaining input can create the regression. -/
theorem regressed_has_pending {cfg : Inputs} {s : State} (reached : Reached cfg s) (src : Source)
    (regressed : s.rdmaTail src < s.rdmaHead src) : 0 < s.remaining src := by
  induction reached with
  | initial => simp [initial] at regressed
  | @step before after reached edge ih =>
    obtain ⟨event, edge⟩ := edge
    have inv := reached_invariant reached
    by_cases old : before.rdmaTail src < before.rdmaHead src
    · exact (regressed_column_frozen inv edge src old).2.2 ▸ ih old
    have cached := Nat.le_of_not_gt old
    by_cases sampled : ∀ tail, event = .pollSource src (some tail) → before.rdmaTail src ≤ tail
    · exact (Nat.not_le_of_gt regressed (cache_column_step inv edge src cached sampled)).elim
    obtain ⟨tail, invalid⟩ := Classical.not_forall.mp sampled
    have action : event = .pollSource src (some tail) := by
      by_cases same : event = .pollSource src (some tail)
      · exact same
      · exact (invalid (fun equal => (same equal).elim)).elim
    subst event
    cases edge with
    | poll _ admitted =>
      exact admitted.1.1

theorem regressed_column_frozen_suffix {cfg : Inputs} {s t : State} {frames : List Frame}
    (reached : Reached cfg s) (trace : Continuation cfg s t frames) (src : Source)
    (regressed : s.rdmaTail src < s.rdmaHead src) :
    t.rdmaTail src = s.rdmaTail src ∧ t.rdmaHead src = s.rdmaHead src ∧
      t.remaining src = s.remaining src := by
  induction trace with
  | initial => exact ⟨rfl, rfl, rfl⟩
  | append prior edge ih =>
    obtain ⟨tail, head, pending⟩ := ih
    have frozen := regressed_column_frozen (reached_invariant (Continuation.reached prior reached))
      edge src (by rw [tail, head]; exact regressed)
    exact ⟨frozen.1.trans tail, frozen.2.1.trans head, frozen.2.2.trans pending⟩

theorem retired_no_pending {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (retired : s.phase = .retired) : ¬ s.hasPending := by
  cases reached with
  | initial => simp [initial] at retired
  | step _ edge =>
    obtain ⟨event, edge⟩ := edge
    have action := (step_retires_iff edge).mp retired
    subst event
    cases edge with
    | retire _ done => exact done

theorem regressed_blocks_retirement {cfg : Inputs} {s t : State} {frames : List Frame}
    (reached : Reached cfg s) (trace : Continuation cfg s t frames) (src : Source)
    (regressed : s.rdmaTail src < s.rdmaHead src) :
    t.phase ≠ .retired := by
  intro retired
  have frozen := regressed_column_frozen_suffix reached trace src regressed
  have pending := regressed_has_pending reached src regressed
  exact retired_no_pending (trace.reached reached) retired ⟨src, frozen.2.2 ▸ pending⟩

theorem remaining_pos_iff {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (well : cfg.wellFormed) (src : Source) :
    0 < s.remaining src ↔ s.inspectedPrefix src < cfg.total src := by
  have counted := (conservation reached well src).2
  omega

theorem pending_before_batch {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (looking : s.phase = .nvlRoom ∨ s.phase = .poll) : s.hasPending := by
  induction reached with
  | initial => simp [initial] at looking
  | step _ edge ih =>
    obtain ⟨_, edge⟩ := edge
    cases edge with
    | outer _ pending => exact pending
    | readNvlHead phase _ _ => exact ih (Or.inl phase)
    | room phase _ => exact ih (Or.inl phase)
    | @poll sample phase _ => exact ih (Or.inr phase)
    | inspect => simp [State.inspected] at looking
    | copy => simp [State.selected] at looking
    | report => simp [State.reported] at looking
    | skip | waited | publish | retire => simp at looking

theorem retired_heads {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (well : cfg.wellFormed) (retired : s.phase = .retired) (src : Source) :
    s.rdmaHead src = cfg.total src := by
  have account := conservation reached well src
  have done := retired_no_pending reached retired
  have remaining : s.remaining src ≤ 0 := Int.le_of_not_gt (fun pos => done ⟨src, pos⟩)
  simp [State.inspectedPrefix, retired] at account
  omega

#assert_proof_axioms Continuation.reached
#assert_proof_axioms Continuation.extend
#assert_proof_axioms healthy_step
#assert_proof_axioms regressed_blocks_retirement

end N9.ForwarderBatch
