import ForwarderBatchService

namespace N9.ForwarderBatch

open CommVerify.Readers.Reuse (Trace)

private theorem source_cases (src : Source) : src = 0 ∨ src = 1 := by
  decide +revert

private theorem next_candidate {s : State} (sample : Option Nat) {src : Source}
    (other : src ≠ s.candidate) : (s.polled sample).candidate = src := by
  have swapped (previous other : Source) : other ≠ previous →
      Fin.ofNat 2 (previous.val + program.sourceAdvance) = other := by
    decide +revert
  exact swapped s.candidate src other

private theorem needs_input {cfg : Inputs} {w : PublicationWindow cfg} {start s : State}
    (scope : w.Scope start s) (phase : s.phase = .nvlRoom ∨ s.phase = .poll)
    (unfinished : ¬ w.Drained s) :
    ∃ src, s.rdmaHead src < w.tail src := by
  by_cases below : ∃ src, s.rdmaHead src < w.tail src
  · exact below
  · have heads : ∀ src, s.rdmaHead src = w.tail src := by
      intro src
      have lower := Nat.le_trans (scope.healthy src) (scope.within src)
      exact Nat.le_antisymm lower (Nat.le_of_not_gt (fun small => below ⟨src, small⟩))
    refine (unfinished ⟨heads, scope.tails_at_heads heads, ?_,
      Or.inl (pending_before_batch scope.reached phase)⟩).elim
    rcases phase with phase | phase <;> simp [phase]

private theorem poll_ready_at_window {cfg : Inputs} {w : PublicationWindow cfg} {start s : State}
    {sample : Option Nat} (scope : w.Scope start s) (well : cfg.wellFormed)
    (phase : s.phase = .poll) (admitted : s.admitsPoll cfg sample)
    (observed : w.exactSamples s (.pollSource s.candidate sample)) :
    s.pollReady sample ↔ s.rdmaHead s.candidate < w.tail s.candidate := by
  have unread (short : s.rdmaHead s.candidate < w.tail s.candidate) :
      0 < s.remaining s.candidate := by
    apply (remaining_pos_iff scope.reached well s.candidate).mpr
    simpa [State.inspectedPrefix, phase] using Nat.lt_of_lt_of_le short (w.bounded s.candidate)
  cases sample with
  | none =>
    change ¬ s.readsRdmaTail at admitted
    change (0 < s.remaining s.candidate ∧ s.rdmaHead s.candidate < s.rdmaTail s.candidate) ↔ _
    constructor
    · exact fun ready => Nat.lt_of_lt_of_le ready.2 (scope.within s.candidate)
    · intro short
      have nonempty := unread short
      have strict := Nat.lt_of_le_of_ne (scope.healthy s.candidate)
        (fun equal => admitted ⟨nonempty, equal⟩)
      exact ⟨nonempty, strict⟩
  | some tail =>
    change tail = w.tail s.candidate at observed
    change (0 < s.remaining s.candidate ∧ s.rdmaHead s.candidate < tail) ↔ _
    rw [observed]
    exact ⟨And.right, fun short => ⟨unread short, short⟩⟩

private theorem choose_step {cfg : Inputs} {w : PublicationWindow cfg} {start s : State}
    {service : Service} (well : cfg.wellFormed) (scope : w.Scope start s)
    (available : w.Ready start service) (unfinished : ¬ w.Drained s) :
    ∃ event t, w.ServedStep service s event t := by
  cases phase : s.phase with
  | outer =>
    by_cases pending : s.hasPending
    · exact ⟨_, _, Step.outer phase pending, trivial, trivial⟩
    · exact ⟨_, _, Step.retire phase pending, trivial, trivial⟩
  | nvlRoom =>
    by_cases room : s.hasNvlRoom cfg
    · exact ⟨_, _, Step.room phase room, trivial, trivial⟩
    · exact ⟨_, _, Step.readNvlHead phase room (Nat.le_refl s.nvlPublished),
        rfl, available.nvl scope phase room⟩
  | poll =>
    by_cases reads : s.readsRdmaTail
    · exact ⟨_, _, Step.poll (sample := some (w.tail s.candidate)) phase
        ⟨reads, w.bounded s.candidate⟩, rfl, available.rdma scope phase reads⟩
    · exact ⟨_, _, Step.poll (sample := none) phase reads, trivial, trivial⟩
  | loop b =>
    by_cases inside : b.ordinal < b.limit
    · exact ⟨_, _, Step.inspect phase inside, trivial, available.read scope phase inside⟩
    · exact ⟨_, _, Step.report phase inside, trivial, trivial⟩
  | route b =>
    cases routed : cfg.routed b.source b.ordinal with
    | false => exact ⟨_, _, Step.skip phase routed, trivial, trivial⟩
    | true => exact ⟨_, _, Step.copy phase routed, trivial,
        available.copy scope phase routed (nvl_copy_has_slot scope.reached phase well)⟩
  | waitCopy b =>
    exact ⟨_, _, Step.waited phase, trivial, available.fullWait scope phase⟩
  | publish =>
    exact ⟨_, _, Step.publish phase, trivial, trivial⟩
  | retired =>
    have heads : ∀ src, s.rdmaHead src = w.tail src := by
      intro src
      have finished := retired_heads scope.reached well phase src
      exact Nat.le_antisymm (Nat.le_trans (scope.healthy src) (scope.within src)) (finished ▸ w.bounded src)
    exact (unfinished ⟨heads, scope.tails_at_heads heads, by simp [phase], Or.inr phase⟩).elim

private def Event.inspectedSource : Event → Option Source
  | .inspect src _ _ _ => some src
  | _ => none

private theorem remaining_delta {cfg : Inputs} {s t : State} {event : Event} (edge : Step cfg s event t)
    (src : Source) :
    t.remaining src = s.remaining src - (if event.inspectedSource = some src then 1 else 0) := by
  cases edge with
  | @inspect b _ _ =>
    by_cases chosen : src = b.source
    · subst src
      simp [State.inspected, Event.inspectedSource]
    · simp [State.inspected, Event.inspectedSource, chosen, Ne.symm chosen]
  | outer | readNvlHead | room | poll | skip | copy | waited | report | publish | retire =>
    simp [Event.inspectedSource] <;> rfl

private theorem inspected_delta {cfg : Inputs} {s t : State} {event : Event} (inv : Invariant cfg s)
    (edge : Step cfg s event t) (src : Source) :
    t.inspectedPrefix src = s.inspectedPrefix src + (if event.inspectedSource = some src then 1 else 0) := by
  have before := inv.balance src
  have after := (invariant_step edge inv).balance src
  have debited := remaining_delta edge src
  by_cases source : event.inspectedSource = some src <;> simp [source] at debited ⊢ <;> omega

private def State.inspectedCount (s : State) : Nat :=
  s.inspectedPrefix 0 + s.inspectedPrefix 1

private def State.committedCount (s : State) : Nat :=
  s.rdmaHead 0 + s.rdmaHead 1

private theorem inspected_count_delta {cfg : Inputs} {s t : State} {event : Event} (inv : Invariant cfg s)
    (edge : Step cfg s event t) :
    t.inspectedCount = s.inspectedCount + (if event.inspectedSource.isSome then 1 else 0) := by
  unfold State.inspectedCount
  rw [inspected_delta inv edge 0, inspected_delta inv edge 1]
  cases sampled : event.inspectedSource with
  | none => simp
  | some src =>
    rcases source_cases src with rfl | rfl <;> simp <;> omega

private theorem report_count_grows {cfg : Inputs} {s : State} {b : Batch} (reached : Reached cfg s)
    (phase : s.phase = .loop b) (exited : ¬ b.ordinal < b.limit) :
    s.committedCount < (s.reported b).committedCount := by
  have edge := Step.report (cfg := cfg) phase exited
  obtain ⟨issued, _, _, committed, _, _⟩ :=
    actual_batch_store reached edge b.source b.limit (by simp [Event.reportAt])
  have inv := reached_invariant reached
  have h0 := head_step_le inv edge 0
  have h1 := head_step_le inv edge 1
  rw [← committed] at issued
  rcases source_cases b.source with a | a <;> rw [a] at issued <;> unfold State.committedCount <;> omega

private def PublicationWindow.size {cfg : Inputs} (w : PublicationWindow cfg) : Nat :=
  w.tail 0 + w.tail 1

private theorem inspected_le_size {cfg : Inputs} {w : PublicationWindow cfg} {start s : State}
    (scope : w.Scope start s) : s.inspectedCount ≤ w.size :=
  Nat.add_le_add (scope.inspected_le 0) (scope.inspected_le 1)

private theorem committed_le_size {cfg : Inputs} {w : PublicationWindow cfg} {start s : State}
    (scope : w.Scope start s) : s.committedCount ≤ w.size :=
  Nat.add_le_add (Nat.le_trans (scope.healthy 0) (scope.within 0))
    (Nat.le_trans (scope.healthy 1) (scope.within 1))

private def PublicationWindow.controlRank {cfg : Inputs} (w : PublicationWindow cfg) (s : State) : Nat :=
  match s.phase with
  | .retired => 0
  | .loop _ => 1
  | .waitCopy _ => 2
  | .route _ => 3
  | .poll => if s.rdmaHead s.candidate < w.tail s.candidate then 2 else 3
  | .nvlRoom => if s.hasNvlRoom cfg then 4 else 5
  | .outer => 6
  | .publish => 7

/-- A bound on the number of abstract events in the selected suffix.
Unsuccessful environmental offers need not lower this bound. -/
def PublicationWindow.cost {cfg : Inputs} (w : PublicationWindow cfg) (s : State) : Nat :=
  3 * (w.size - s.inspectedCount) + 7 * (w.size - s.committedCount) + w.controlRank s

theorem PublicationWindow.cost_le {cfg : Inputs} (w : PublicationWindow cfg) (s : State) :
    w.cost s ≤ 10 * (w.tail 0 + w.tail 1) + 7 := by
  have score : w.controlRank s ≤ 7 := by
    cases phase : s.phase <;> simp [PublicationWindow.controlRank, phase] <;> split <;> decide
  unfold PublicationWindow.cost PublicationWindow.size at *
  omega

private theorem cost_lt_of_phase {cfg : Inputs} {w : PublicationWindow cfg} {s t : State}
    (inspected : t.inspectedCount = s.inspectedCount)
    (committed : t.committedCount = s.committedCount)
    (control : w.controlRank t < w.controlRank s) : w.cost t < w.cost s := by
  simpa [PublicationWindow.cost, inspected, committed] using
    Nat.add_lt_add_left control (3 * (w.size - s.inspectedCount) + 7 * (w.size - s.committedCount))

private theorem decrease {cfg : Inputs} {w : PublicationWindow cfg} {start s t : State} {event : Event}
    (well : cfg.wellFormed) (scope : w.Scope start s) (unfinished : ¬ w.Drained s)
    (edge : Step cfg s event t) (exactSamples : w.exactSamples s event) :
    w.cost t < w.cost s := by
  have next := scope.step edge exactSamples
  have counted := inspected_count_delta (reached_invariant scope.reached) edge
  cases edge with
  | outer phase _ =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase]
      split <;> decide
  | @readNvlHead head phase waiting _ =>
    change head = s.nvlPublished at exactSamples
    subst head
    have room := nvl_room_from_public_ack scope.reached phase well
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · have updated : ({s with phase := .nvlRoom, nvlHead := s.nvlPublished} : State).hasNvlRoom cfg := room
      simp [PublicationWindow.controlRank, phase, waiting, updated]
  | room phase room =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase, room]
      split <;> decide
  | @poll sample phase admitted =>
    have ready := poll_ready_at_window scope well phase admitted exactSamples
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · by_cases found : s.pollReady sample
      · have advanced : (s.polled sample).phase =
          .loop ⟨s.candidate, s.rdmaHead s.candidate, s.polledTail sample, 0⟩ := by
          simp [State.polled, found]
        simp [PublicationWindow.controlRank, advanced, phase, ready.mp found]
      · have missed : ¬ s.rdmaHead s.candidate < w.tail s.candidate := fun h => found (ready.mpr h)
        obtain ⟨src, work⟩ := needs_input scope (Or.inr phase) unfinished
        have other : src ≠ s.candidate := fun same => missed (by simpa [same] using work)
        have candidate := next_candidate sample other
        have readyNext : (s.polled sample).rdmaHead (s.polled sample).candidate <
            w.tail (s.polled sample).candidate := by
          rw [candidate]
          exact work
        have stays : (s.polled sample).phase = .poll := by simp [State.polled, found]
        simp [PublicationWindow.controlRank, stays, readyNext, phase, missed]
  | @inspect b phase _ =>
    simp only [Event.inspectedSource, Option.isSome_some, ↓reduceIte] at counted
    have bounded := inspected_le_size next
    have commits : (s.inspected b).committedCount = s.committedCount := rfl
    rw [PublicationWindow.cost, PublicationWindow.cost, commits, counted]
    have before : w.controlRank s = 1 := by simp [PublicationWindow.controlRank, phase]
    have after : w.controlRank (s.inspected b) = 3 := by simp [PublicationWindow.controlRank, State.inspected]
    rw [before, after]
    omega
  | skip phase _ =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase]
  | copy phase _ =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase, State.selected]
  | waited phase =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase]
  | @report b phase exited =>
    have grew := report_count_grows scope.reached phase exited
    have bounded := committed_le_size next
    have inspected : (s.reported b).inspectedCount = s.inspectedCount := by
      simpa [Event.inspectedSource] using counted
    rw [PublicationWindow.cost, PublicationWindow.cost, inspected]
    have before : w.controlRank s = 1 := by simp [PublicationWindow.controlRank, phase]
    have after : w.controlRank (s.reported b) = 7 := by simp [PublicationWindow.controlRank, State.reported]
    rw [before, after]
    omega
  | publish phase =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase]
  | retire phase _ =>
    refine cost_lt_of_phase ?_ ?_ ?_
    · simpa [Event.inspectedSource] using counted
    · rfl
    · simp [PublicationWindow.controlRank, phase]

private theorem prepend {cfg : Inputs} {w : PublicationWindow cfg} {service : Service}
    {s t last : State} {event : Event} {rest : List Frame}
    (head : w.ServedStep service s event t) (tail : ServedContinuation w service t last rest) :
    ServedContinuation w service s last (⟨s, event, t⟩ :: rest) := by
  induction tail with
  | initial => exact Trace.initial.append head
  | append _ edge ih => exact ih.append edge

/-- Charge every selected event to the initial potential and retain the
unused potential of the drained state for a later publication window. -/
theorem PublicationWindow.advance_to_window_budget {cfg : Inputs} (w : PublicationWindow cfg)
    {start : State} {service : Service} (well : cfg.wellFormed)
    (reached : Reached cfg start) (healthy : start.cacheHealthy)
    (within : ∀ src, start.rdmaTail src ≤ w.tail src) (available : w.Ready start service) :
    ∃ final frames, ServedContinuation w service start final frames ∧
      w.Drained final ∧ frames.length + w.cost final ≤ w.cost start := by
  have drain (budget : Nat) (s : State) (scope : w.Scope start s) (fits : w.cost s ≤ budget) :
      ∃ final frames, ServedContinuation w service s final frames ∧
        w.Drained final ∧ frames.length + w.cost final ≤ budget := by
    induction budget using Nat.strongRecOn generalizing s with
    | ind budget ih =>
      by_cases done : w.Drained s
      · exact ⟨s, [], .initial, done, by simpa using fits⟩
      · obtain ⟨event, next, edge⟩ := choose_step well scope available done
        have lower := decrease well scope done edge.1 edge.2.1
        have nextScope := scope.step edge.1 edge.2.1
        obtain ⟨final, rest, continued, goal, length⟩ :=
          ih (w.cost next) (Nat.lt_of_lt_of_le lower fits) next nextScope (Nat.le_refl _)
        exact ⟨final, _, prepend edge continued, goal, by simp; omega⟩
  exact drain (w.cost start) start ⟨reached, healthy, within, fun _ => Nat.le_refl _⟩ (Nat.le_refl _)

/-- Drain the supplied publication window from any reached, healthy cut.
This returns the same labeled source trace with explicit external service. -/
theorem PublicationWindow.advance_to_window {cfg : Inputs} (w : PublicationWindow cfg)
    {start : State} {service : Service} (well : cfg.wellFormed)
    (reached : Reached cfg start) (healthy : start.cacheHealthy)
    (within : ∀ src, start.rdmaTail src ≤ w.tail src) (available : w.Ready start service) :
    ∃ final frames, ServedContinuation w service start final frames ∧
      w.Drained final ∧ frames.length ≤ w.cost start := by
  obtain ⟨final, frames, trace, drained, budget⟩ :=
    w.advance_to_window_budget well reached healthy within available
  exact ⟨final, frames, trace, drained, Nat.le_trans (Nat.le_add_right _ _) budget⟩

theorem drained_reports {cfg : Inputs} {w : PublicationWindow cfg} {s : State}
    (reached : Reached cfg s) (done : w.Drained s) (src : Source) :
    s.reportValue src = w.tail src ∧
      s.lastBatchStore src = if w.tail src = 0 then none else some (w.tail src) := by
  have store := (reached_invariant reached).stores src
  rw [done.heads src] at store
  refine ⟨?_, store⟩
  rw [State.reportValue, store]
  by_cases empty : w.tail src = 0 <;> simp [empty, source_initialization.2.1]

theorem drained_inspected {cfg : Inputs} {w : PublicationWindow cfg} {s : State}
    (reached : Reached cfg s) (done : w.Drained s) (src : Source) :
    s.inspectedPrefix src = w.tail src := by
  have inv := reached_invariant reached
  cases phase : s.phase with
  | loop b | route b | waitCopy b =>
    have bound : s.rdmaHead b.source < s.rdmaTail b.source := by
      have bounds := inv.bounds
      simp only [State.batchBounds, phase] at bounds
      exact Nat.lt_of_lt_of_le bounds.positive bounds.fromTail
    rw [done.heads, done.tails] at bound
    exact (Nat.lt_irrefl _ bound).elim
  | outer | nvlRoom | poll | publish | retired =>
    simpa [State.inspectedPrefix, phase] using done.heads src

theorem drained_cost_after_expansion {cfg : Inputs} {before after : PublicationWindow cfg}
    {s : State} (reached : Reached cfg s) (done : before.Drained s) :
    after.cost s ≤ before.cost s + 10 * ((after.tail 0 + after.tail 1) -
      (before.tail 0 + before.tail 1)) := by
  have control : after.controlRank s ≤ before.controlRank s := by
    cases phase : s.phase with
    | poll =>
      have exhausted : ¬ s.rdmaHead s.candidate < before.tail s.candidate := by
        simp [done.heads]
      simp [PublicationWindow.controlRank, phase, exhausted]
      split <;> decide
    | outer | nvlRoom | loop | route | waitCopy | publish | retired =>
      simp [PublicationWindow.controlRank, phase]
  have inspected : s.inspectedCount = before.size := by
    simp [State.inspectedCount, PublicationWindow.size, drained_inspected reached done]
  have committed : s.committedCount = before.size := by
    simp [State.committedCount, PublicationWindow.size, done.heads]
  unfold PublicationWindow.cost
  rw [inspected, committed]
  change _ ≤ _ + 10 * (after.size - before.size)
  omega

#assert_proof_axioms PublicationWindow.cost_le
#assert_proof_axioms PublicationWindow.advance_to_window
#assert_proof_axioms PublicationWindow.advance_to_window_budget
#assert_proof_axioms drained_reports
#assert_proof_axioms drained_inspected
#assert_proof_axioms drained_cost_after_expansion

end N9.ForwarderBatch
