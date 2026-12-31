import ForwarderBatchCache

namespace N9.ForwarderBatch

private def State.batchNvl (s : State) (cfg : Inputs) (b : Batch) : Prop :=
  s.nvlTail = s.nvlPublished + b.sent ∧
    s.nvlPublished + cfg.nvlChunk ≤ cfg.nvlCapacity + s.nvlHead

/-- The room test reserves one full chunk. During a batch the NVL tail
tracks selected records. The clip prevents an additional selection at
the limit. Publication reestablishes equality of local and public tails. -/
def State.nvlBounds (s : State) (cfg : Inputs) : Prop :=
  s.nvlHead ≤ s.nvlPublished ∧
    match s.phase with
    | .outer | .nvlRoom | .retired => s.nvlTail = s.nvlPublished
    | .poll => s.nvlTail = s.nvlPublished ∧ s.hasNvlRoom cfg
    | .loop b => s.batchNvl cfg b ∧ b.sent ≤ cfg.nvlChunk ∧
        (b.sent = cfg.nvlChunk → ¬ b.ordinal < b.limit)
    | .route b => s.batchNvl cfg b ∧ b.sent < cfg.nvlChunk
    | .waitCopy b => s.batchNvl cfg b ∧ b.sent ≤ cfg.nvlChunk ∧
        (b.sent = cfg.nvlChunk → b.limit = b.ordinal + 1)
    | .publish => s.nvlPublished ≤ s.nvlTail ∧ s.nvlTail ≤ cfg.nvlCapacity + s.nvlHead

private theorem nvl_initial (cfg : Inputs) : (initial cfg).nvlBounds cfg := by
  simp [State.nvlBounds, initial]

private theorem nvl_step {cfg : Inputs} {s t : State} {event : Event}
    (edge : Step cfg s event t) (positive : 0 < cfg.nvlChunk)
    (bounds : s.nvlBounds cfg) : t.nvlBounds cfg := by
  obtain ⟨head, bounds⟩ := bounds
  cases edge with
  | outer phase _ =>
    exact ⟨head, by simpa [phase] using bounds⟩
  | readNvlHead phase _ acknowledged =>
    exact ⟨acknowledged, by simpa [phase] using bounds⟩
  | room phase room =>
    exact ⟨head, by simpa [phase] using bounds, room⟩
  | @poll sample phase _ =>
    have reservation : s.nvlTail = s.nvlPublished ∧ s.hasNvlRoom cfg := by
      simpa [phase] using bounds
    by_cases ready : s.pollReady sample
    · have slot : s.nvlPublished + cfg.nvlChunk ≤ cfg.nvlCapacity + s.nvlHead := by
        rw [← reservation.1]
        exact reservation.2
      refine ⟨head, ?_⟩
      simp [State.polled, ready, State.batchNvl, reservation.1, slot]
      omega
    · exact ⟨head, by simpa [State.polled, ready, State.hasNvlRoom] using reservation⟩
  | @inspect b phase inside =>
    simp only [phase] at bounds
    have room : b.sent < cfg.nvlChunk := by
      by_cases full : b.sent = cfg.nvlChunk
      · exact (bounds.2.2 full inside).elim
      · have := bounds.2.1
        omega
    exact ⟨head, bounds.1, room⟩
  | @skip b phase _ =>
    simp only [phase] at bounds
    exact ⟨head, bounds.1, Nat.le_of_lt bounds.2,
      fun full => (Nat.ne_of_lt bounds.2 full).elim⟩
  | @copy b phase _ =>
    simp only [phase] at bounds
    obtain ⟨⟨tail, room⟩, sent⟩ := bounds
    refine ⟨head, ?_⟩
    change (s.selected cfg b).batchNvl cfg (b.select cfg) ∧
      (b.select cfg).sent ≤ cfg.nvlChunk ∧
      ((b.select cfg).sent = cfg.nvlChunk → (b.select cfg).limit = (b.select cfg).ordinal + 1)
    refine ⟨⟨?_, room⟩, sent, ?_⟩
    · change s.nvlTail + 1 = s.nvlPublished + (b.sent + 1)
      omega
    · intro full
      change b.sent + 1 = cfg.nvlChunk at full
      simp [Batch.select, full]
  | @waited b phase =>
    simp only [phase] at bounds
    refine ⟨head, bounds.1, bounds.2.1, ?_⟩
    intro full
    change b.sent = cfg.nvlChunk at full
    change ¬ b.ordinal + 1 < b.limit
    simp [bounds.2.2 full]
  | @report b phase _ =>
    simp only [phase, State.batchNvl] at bounds
    obtain ⟨⟨tail, room⟩, sent, _⟩ := bounds
    refine ⟨head, ?_⟩
    change s.nvlPublished ≤ s.nvlTail ∧ s.nvlTail ≤ cfg.nvlCapacity + s.nvlHead
    omega
  | publish phase =>
    simp only [phase] at bounds
    exact ⟨Nat.le_trans head bounds.1, rfl⟩
  | retire phase _ =>
    exact ⟨head, by simpa [phase] using bounds⟩

theorem reached_nvl_bounds {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (positive : 0 < cfg.nvlChunk) :
    s.nvlBounds cfg :=
  CommVerify.Reachable.invariant (inv := fun s => s.nvlBounds cfg) reached (nvl_initial cfg)
    (fun ⟨_, edge⟩ bounds => nvl_step edge positive bounds)

theorem nvl_room_from_public_ack {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (phase : s.phase = .nvlRoom) (well : cfg.wellFormed) :
    ({s with nvlHead := s.nvlPublished} : State).hasNvlRoom cfg := by
  have tail : s.nvlTail = s.nvlPublished := by
    simpa [phase] using (reached_nvl_bounds reached well.2.1).2
  have chunk := well.2.2.1
  change s.nvlTail + cfg.nvlChunk ≤ cfg.nvlCapacity + s.nvlPublished
  omega

theorem nvl_copy_has_slot {cfg : Inputs} {s : State} {b : Batch} (reached : Reached cfg s)
    (phase : s.phase = .route b) (well : cfg.wellFormed) :
    s.nvlTail < cfg.nvlCapacity + s.nvlHead := by
  have bounds := (reached_nvl_bounds reached well.2.1).2
  simp only [phase, State.batchNvl] at bounds
  obtain ⟨⟨tail, room⟩, sent⟩ := bounds
  omega

#assert_proof_axioms reached_nvl_bounds
#assert_proof_axioms nvl_room_from_public_ack
#assert_proof_axioms nvl_copy_has_slot

end N9.ForwarderBatch
