import ForwarderBatchInvariant

namespace N9.ForwarderBatch

def Event.reportAt (address : ReportAddress) : Event → Option Nat
  | .batchStore written value => if written = address then some value else none
  | _ => none

/-- Most recent batch store in the given chronological source trace. The
coordinator's clearing store is accounted for in the initial state. -/
def latestBatchReport (frames : List Frame) (address : ReportAddress) : Option Nat :=
  frames.reverse.findSome? (fun frame => frame.action.reportAt address)

theorem latest_report_matches_state {cfg : Inputs} {s : State} {frames : List Frame}
    (run : Run cfg s frames) (src : Source) :
    latestBatchReport frames (cfg.owner.report src) = s.lastBatchStore src := by
  induction run with
  | initial => rfl
  | append prior edge ih =>
    unfold latestBatchReport at ih
    simp only [latestBatchReport, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.findSome?_cons]
    rw [ih]
    cases edge with
    | @report b _ _ =>
      by_cases same : src = b.source
      · subst src
        simp [Event.reportAt, State.reported]
      · simp [Event.reportAt, State.reported, Owner.report_eq_iff, Ne.symm same, same]
    | outer | readNvlHead | room | poll | inspect | skip | copy | waited | publish | retire =>
      rfl

theorem no_batch_report_iff {frames : List Frame} {address : ReportAddress} :
    latestBatchReport frames address = none ↔
      ∀ frame ∈ frames, frame.action.reportAt address = none := by
  simp [latestBatchReport, List.findSome?_eq_none_iff]

/-- Identify a concrete last occurrence, even when other sources wrote
after this occurrence. -/
theorem latest_report_occurrence {frames : List Frame} {address : ReportAddress} {tail : Nat}
    (found : latestBatchReport frames address = some tail) :
    ∃ (earlier : List Frame) (store : Frame) (later : List Frame),
      frames = earlier ++ store :: later ∧
      store.action = .batchStore address tail ∧
      ∀ frame ∈ later, frame.action.reportAt address = none := by
  obtain ⟨later, store, earlier, chronological, written, noLater⟩ :=
    List.findSome?_eq_some_iff.mp found
  refine ⟨earlier.reverse, store, later.reverse, ?_, ?_, ?_⟩
  · simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse chronological
  · cases action : store.action <;> simp_all [Event.reportAt]
  · intro frame inside
    exact noLater frame (List.mem_reverse.mp inside)

theorem actual_batch_store {cfg : Inputs} {s t : State} {event : Event}
    (reached : Reached cfg s) (edge : Step cfg s event t) (src : Source) (value : Nat)
    (issued : event.reportAt (cfg.owner.report src) = some value) :
    s.rdmaHead src < value ∧ value = s.inspectedPrefix src ∧ value ≤ cfg.total src ∧
      t.rdmaHead src = value ∧ t.reportValue src = value ∧ t.phase = .publish := by
  cases edge with
  | @report b phase exited =>
    have inv := reached_invariant reached
    have bounded : BatchBounds s b 0 := by simpa [State.batchBounds, phase] using inv.bounds
    simp only [Event.reportAt, Owner.report_eq_iff] at issued
    split at issued
    · rename_i same
      obtain rfl : src = b.source := same.symm
      obtain rfl : b.limit = value := Option.some.inj issued
      have endIndex : b.ordinal = b.limit := by
        have := bounded.cursor
        omega
      exact ⟨bounded.positive, by simp [State.inspectedPrefix, phase, endIndex],
        Nat.le_trans bounded.fromTail (inv.tailBound b.source),
        by simp [State.reported], by simp [State.reported, State.reportValue], rfl⟩
    · contradiction
  | outer | readNvlHead | room | poll | inspect | skip | copy | waited | publish | retire =>
    simp [Event.reportAt] at issued

/-- Once a source has reported through its end, subsequent legal steps for
this owner leave that store in place, even when the other source remains live. -/
theorem completed_source_stable {cfg : Inputs} {s t : State} {event : Event}
    (reached : Reached cfg s) (edge : Step cfg s event t) (src : Source)
    (finished : s.rdmaHead src = cfg.total src) :
    t.rdmaHead src = cfg.total src ∧ t.lastBatchStore src = s.lastBatchStore src ∧
      event.reportAt (cfg.owner.report src) = none := by
  cases edge with
  | @report b phase _ =>
    by_cases same : src = b.source
    · subst src
      have inv := reached_invariant reached
      have bound : BatchBounds s b 0 := by simpa [State.batchBounds, phase] using inv.bounds
      have other := Nat.le_trans bound.fromTail (inv.tailBound b.source)
      have progress := bound.positive
      omega
    · simpa [State.reported, Event.reportAt, Owner.report_eq_iff, same, Ne.symm same] using finished
  | outer | readNvlHead | room | poll | inspect | skip | copy | waited | publish | retire =>
    exact ⟨finished, rfl, rfl⟩

theorem no_step_after_retirement {cfg : Inputs} {s t : State} {event : Event}
    (retired : s.phase = .retired) : ¬ Step cfg s event t := by
  intro step
  cases step <;> simp_all

theorem step_retires_iff {cfg : Inputs} {s t : State} {event : Event} (edge : Step cfg s event t) :
    t.phase = .retired ↔ event = .retire cfg.owner := by
  cases edge with
  | readNvlHead phase _ _ => simp [phase]
  | @poll sample _ _ => simp [State.polled]; split <;> simp
  | inspect => simp [State.inspected]
  | copy => simp [State.selected]
  | report => simp [State.reported]
  | outer | room | skip | waited | publish | retire => simp

/-- Cut at the actual retirement event. The report-store search ends in the
prefix preceding it. Zero-length sources have only the initialization value. -/
theorem retirement_cut {cfg : Inputs} {s : State} {frames : List Frame}
    (run : Run cfg s frames) (well : cfg.wellFormed) (retired : s.phase = .retired) :
    s.retiredBit = true ∧
      ∃ before prior, Run cfg before prior ∧
        frames = prior ++ [⟨before, .retire cfg.owner, s⟩] ∧
        ∀ src, before.remaining src = 0 ∧ before.rdmaHead src = cfg.total src ∧
          latestBatchReport prior (cfg.owner.report src) =
            (if cfg.total src = 0 then none else some (cfg.total src)) ∧
          s.reportValue src = cfg.total src := by
  cases run with
  | initial => simp [initial] at retired
  | @append before final frames event earlier edge =>
    have retireEvent := (step_retires_iff edge).mp retired
    subst event
    cases edge with
    | retire phase done =>
      refine ⟨rfl, before, frames, earlier, rfl, ?_⟩
      intro src
      have account := conservation earlier.reachable well src
      have nonpositive : before.remaining src ≤ 0 :=
        Int.le_of_not_gt (fun pos => done ⟨src, pos⟩)
      have remaining : before.remaining src = 0 := by omega
      have count : before.rdmaHead src = cfg.total src := by
        simp [remaining, State.inspectedPrefix, phase] at account
        exact_mod_cast account
      have stores := (reached_invariant earlier.reachable).stores src
      rw [count] at stores
      refine ⟨remaining, count, (latest_report_matches_state earlier src).trans stores, ?_⟩
      change before.reportValue src = cfg.total src
      rw [State.reportValue, stores]
      by_cases empty : cfg.total src = 0
      · simp [empty, source_initialization.2.1]
      · simp [empty]

/-- A successful one-event execution is available for the zero-input control
after its metadata and coordinator initialization have completed. -/
theorem zero_input_retirement {cfg : Inputs} (well : cfg.wellFormed)
    (empty : ∀ src, cfg.total src = 0) :
    ∃ final, Run cfg final [⟨initial cfg, .retire cfg.owner, final⟩] ∧
      final.phase = .retired := by
  have done : ¬ (initial cfg).hasPending := by
    rintro ⟨src, pending⟩
    have count := (conservation (CommVerify.Reachable.initial : Reached cfg (initial cfg)) well src).2
    rw [empty] at count
    omega
  exact ⟨_, CommVerify.Readers.Reuse.Trace.initial.append (Step.retire rfl done), rfl⟩

#assert_proof_axioms latest_report_matches_state
#assert_proof_axioms latest_report_occurrence
#assert_proof_axioms actual_batch_store
#assert_proof_axioms completed_source_stable
#assert_proof_axioms no_step_after_retirement
#assert_proof_axioms retirement_cut
#assert_proof_axioms zero_input_retirement

end N9.ForwarderBatch
