import ForwarderBatch

namespace N9.ForwarderBatch

/-- These reductions check the numeric operands lowered from the actual CUDA. -/
@[simp] theorem source_cache_start :
    program.rdmaHeadInit = 0 ∧ program.rdmaTailInit = 0 ∧
      program.nvlHeadInit = 0 ∧ program.nvlTailInit = 0 := by decide

@[simp] theorem source_debit_one : program.debit = 1 := by decide
@[simp] theorem source_clip_one : program.cutAdvance = 1 := by decide

theorem source_initialization :
    program.unusedLaneRemaining = 0 ∧ program.reportInit = 0 ∧ program.retiredInit = false := by decide

theorem source_poll_stride : program.sourceAdvance = 1 := by decide

/-- Prefix already inspected, obtained from the absolute CUDA loop index.
The route and full-wait phases occur after the current record's debit. -/
def State.inspectedPrefix (s : State) (src : Source) : Nat :=
  match s.phase with
  | .loop b => if src = b.source then b.ordinal else s.rdmaHead src
  | .route b | .waitCopy b => if src = b.source then b.ordinal + 1 else s.rdmaHead src
  | _ => s.rdmaHead src

structure BatchBounds (s : State) (b : Batch) (inFlight : Nat) : Prop where
  fromHead : s.rdmaHead b.source ≤ b.ordinal
  positive : s.rdmaHead b.source < b.limit
  cursor : b.ordinal + inFlight ≤ b.limit
  fromTail : b.limit ≤ s.rdmaTail b.source

def State.batchBounds (s : State) : Prop :=
  match s.phase with
  | .loop b => BatchBounds s b 0
  | .route b | .waitCopy b => BatchBounds s b 1
  | _ => True

structure Invariant (cfg : Inputs) (s : State) : Prop where
  headBound : ∀ src, s.rdmaHead src ≤ cfg.total src
  tailBound : ∀ src, s.rdmaTail src ≤ cfg.total src
  balance : ∀ src, s.remaining src + (s.inspectedPrefix src : Int) = (cfg.metadata src).remaining
  bounds : s.batchBounds
  stores : ∀ src, s.lastBatchStore src = if s.rdmaHead src = 0 then none else some (s.rdmaHead src)
  retired : s.retiredBit = true ↔ s.phase = .retired

theorem invariant_initial (cfg : Inputs) : Invariant cfg (initial cfg) := by
  obtain ⟨_, _, bit⟩ := source_initialization
  exact ⟨by simp [initial], by simp [initial],
    by simp [initial, State.inspectedPrefix], trivial,
    by simp [initial], by simp [initial, bit]⟩

theorem polledTail_bound {cfg : Inputs} {s : State} {sample : Option Nat}
    (cached : ∀ src, s.rdmaTail src ≤ cfg.total src)
    (legal : s.admitsPoll cfg sample) :
    s.polledTail sample ≤ cfg.total s.candidate := by
  cases sample with
  | none => simpa [State.polledTail] using cached s.candidate
  | some tail => exact legal.2

private theorem next_bounds {s : State} {b : Batch} (bounded : BatchBounds s b 1) :
    BatchBounds { s with phase := .loop b.next } b.next 0 := by
  obtain ⟨head, width, cursor, tail⟩ := bounded
  exact ⟨Nat.le_trans head (Nat.le_succ _), width, cursor, tail⟩

private theorem selected_bounds {s : State} {cfg : Inputs} {b : Batch}
    (bounded : BatchBounds s b 1) : BatchBounds (s.selected cfg b) (b.select cfg) 1 := by
  obtain ⟨fromHead, positive, cursor, fromTail⟩ := bounded
  by_cases clip : b.sent + 1 = cfg.nvlChunk
  · simp only [Batch.select, clip, ↓reduceIte, source_clip_one, State.selected]
    refine ⟨fromHead, ?_, Nat.le_refl _, ?_⟩
    · change s.rdmaHead b.source < b.ordinal + 1
      omega
    · change b.ordinal + 1 ≤ s.rdmaTail b.source
      omega
  · simp only [Batch.select, clip, ↓reduceIte, State.selected]
    exact ⟨fromHead, positive, cursor, fromTail⟩

theorem invariant_step {cfg : Inputs} {s t : State} {event : Event}
    (edge : Step cfg s event t) (inv : Invariant cfg s) : Invariant cfg t := by
  obtain ⟨heads, tails, balance, bounds, stores, retired⟩ := inv
  cases edge with
  | outer phase _ =>
    exact ⟨heads, tails, fun src => by simpa [State.inspectedPrefix, phase] using balance src,
      trivial, stores, by simpa [phase] using retired⟩
  | readNvlHead phase _ _ =>
    exact ⟨heads, tails, balance, by simp [State.batchBounds, phase], stores, retired⟩
  | room phase _ =>
    exact ⟨heads, tails, fun src => by simpa [State.inspectedPrefix, phase] using balance src,
      trivial, stores, by simpa [phase] using retired⟩
  | @poll sample phase legal =>
    have published := polledTail_bound tails legal
    have newTails : ∀ src, (s.polled sample).rdmaTail src ≤ cfg.total src := by
      intro src
      by_cases same : src = s.candidate
      · subst src
        simpa [State.polled] using published
      · simpa [State.polled, same] using tails src
    by_cases ready : s.pollReady sample
    · refine ⟨heads, newTails, ?_, ?_, stores, ?_⟩
      · intro src
        by_cases same : src = s.candidate
        · subst src
          simpa [State.polled, State.inspectedPrefix, ready, phase] using balance s.candidate
        · simpa [State.polled, State.inspectedPrefix, ready, phase, same] using balance src
      · unfold State.pollReady at ready
        simp [State.batchBounds, State.polled, show s.pollReady sample from ready]
        exact ⟨Nat.le_refl _, ready.2, Nat.le_of_lt ready.2, by simp⟩
      · simpa [State.polled, ready, phase] using retired
    · exact ⟨heads, newTails,
        fun src => by simpa [State.polled, State.inspectedPrefix, ready, phase] using balance src,
        by simp [State.batchBounds, State.polled, ready], stores,
        by simpa [State.polled, ready, phase] using retired⟩
  | @inspect b phase inside =>
    have prior : BatchBounds s b 0 := by simpa [State.batchBounds, phase] using bounds
    refine ⟨heads, tails, ?_, ?_, stores, ?_⟩
    · intro src
      by_cases same : src = b.source
      · subst src
        have counted := balance b.source
        simp [State.inspectedPrefix, phase] at counted
        simp [State.inspected, State.inspectedPrefix]
        omega
      · simpa [State.inspected, State.inspectedPrefix, phase, same] using balance src
    · exact ⟨prior.fromHead, prior.positive, by omega, prior.fromTail⟩
    · simpa [State.inspected, phase] using retired
  | @skip b phase _ =>
    have prior : BatchBounds s b 1 := by simpa [State.batchBounds, phase] using bounds
    exact ⟨heads, tails,
      fun src => by
        by_cases same : src = b.source
        · subst src
          simpa [State.inspectedPrefix, Batch.next, phase] using balance b.source
        · simpa [State.inspectedPrefix, Batch.next, phase, same] using balance src,
      next_bounds prior, stores, by simpa [phase] using retired⟩
  | @copy b phase _ =>
    have prior : BatchBounds s b 1 := by simpa [State.batchBounds, phase] using bounds
    exact ⟨heads, tails,
      fun src => by
        simpa [State.selected, Batch.select, State.inspectedPrefix, phase] using balance src,
      selected_bounds prior, stores, by simpa [State.selected, phase] using retired⟩
  | @waited b phase =>
    have prior : BatchBounds s b 1 := by simpa [State.batchBounds, phase] using bounds
    exact ⟨heads, tails,
      fun src => by
        by_cases same : src = b.source
        · subst src
          simpa [State.inspectedPrefix, Batch.next, phase] using balance b.source
        · simpa [State.inspectedPrefix, Batch.next, phase, same] using balance src,
      next_bounds prior, stores, by simpa [phase] using retired⟩
  | @report b phase exited =>
    have prior : BatchBounds s b 0 := by simpa [State.batchBounds, phase] using bounds
    have endIndex : b.ordinal = b.limit := by
      have := prior.cursor
      omega
    have progress : b.limit ≠ 0 := by
      have := prior.positive
      omega
    refine ⟨?_, tails, ?_, trivial, ?_, by simpa [State.reported, phase] using retired⟩
    · intro src
      by_cases same : src = b.source
      · subst src
        simpa [State.reported] using Nat.le_trans prior.fromTail (tails b.source)
      · simpa [State.reported, same] using heads src
    · intro src
      by_cases same : src = b.source
      · subst src
        simpa [State.reported, State.inspectedPrefix, phase, endIndex] using balance b.source
      · simpa [State.reported, State.inspectedPrefix, phase, same] using balance src
    · intro src
      by_cases same : src = b.source
      · subst src
        simp [State.reported, progress]
      · simpa [State.reported, same] using stores src
  | publish phase =>
    exact ⟨heads, tails, fun src => by simpa [State.inspectedPrefix, phase] using balance src,
      trivial, stores, by simpa [phase] using retired⟩
  | retire phase _ =>
    exact ⟨heads, tails, fun src => by simpa [State.inspectedPrefix, phase] using balance src,
      trivial, stores, by simp⟩

theorem reached_invariant {cfg : Inputs} {s : State} (run : Reached cfg s) : Invariant cfg s :=
  CommVerify.Reachable.invariant run (invariant_initial cfg) (fun ⟨_, edge⟩ inv => invariant_step edge inv)

theorem inspected_prefix_bound {cfg : Inputs} {s : State} (inv : Invariant cfg s) (src : Source) :
    s.inspectedPrefix src ≤ cfg.total src := by
  cases phase : s.phase with
  | loop b =>
    have bounded : BatchBounds s b 0 := by simpa [State.batchBounds, phase] using inv.bounds
    have endBound := Nat.le_trans bounded.fromTail (inv.tailBound b.source)
    simp [State.inspectedPrefix, phase]
    split
    · subst src
      have := bounded.cursor
      omega
    · exact inv.headBound src
  | route b | waitCopy b =>
    have bounded : BatchBounds s b 1 := by simpa [State.batchBounds, phase] using inv.bounds
    simp [State.inspectedPrefix, phase]
    split
    · subst src
      exact Nat.le_trans bounded.cursor (Nat.le_trans bounded.fromTail (inv.tailBound b.source))
    · exact inv.headBound src
  | outer | nvlRoom | poll | publish | retired =>
    simpa [State.inspectedPrefix, phase] using inv.headBound src

/-- Conservation follows from the actual inspect debit and the independent absolute index. -/
theorem conservation {cfg : Inputs} {s : State} (reached : Reached cfg s)
    (well : cfg.wellFormed) (src : Source) :
    0 ≤ s.remaining src ∧ s.remaining src + (s.inspectedPrefix src : Int) = cfg.total src := by
  have inv := reached_invariant reached
  have counted := inv.balance src
  have prefixBound := inspected_prefix_bound inv src
  have metaNonneg := (well.2.2.2 src).1.2.2.2.2.2
  unfold Inputs.total at prefixBound ⊢
  omega

/-- The source does not test the remaining count immediately before its debit.
The bound on the acquired input prefix supplies that fact. -/
theorem inspected_record_in_range {cfg : Inputs} {s : State} {b : Batch} (reached : Reached cfg s)
    (well : cfg.wellFormed) (phase : s.phase = .loop b) (inside : b.ordinal < b.limit) :
    b.ordinal < (cfg.records b.source).length ∧ 0 < s.remaining b.source := by
  have inv := reached_invariant reached
  have bounded : BatchBounds s b 0 := by simpa [State.batchBounds, phase] using inv.bounds
  have endBound := Nat.le_trans bounded.fromTail (inv.tailBound b.source)
  have lengthEq := (well.2.2.2 b.source).2
  have accounted := (conservation reached well b.source).2
  simp [State.inspectedPrefix, phase] at accounted
  omega

/-- A source with no selected routes can still consume its complete RDMA prefixes. -/
theorem skip_only_has_no_output {cfg : Inputs} {final : State} (skipOnly : cfg.skipOnly)
    (reached : Reached cfg final) : final.nvlTail = 0 := by
  induction reached with
  | initial => exact source_cache_start.2.2.2
  | step earlier edge ih =>
    obtain ⟨_, edge⟩ := edge
    cases edge with
    | @copy b phase selected =>
      have inv := reached_invariant earlier
      have bounded := inv.bounds
      simp only [State.batchBounds, phase] at bounded
      have h := Nat.le_trans bounded.cursor (Nat.le_trans bounded.fromTail (inv.tailBound b.source))
      have unselected := skipOnly b.source b.ordinal (by omega)
      simp [unselected] at selected
    | outer | readNvlHead | room | poll | inspect | skip | waited | report | publish | retire =>
      exact ih

#assert_proof_axioms reached_invariant
#assert_proof_axioms conservation
#assert_proof_axioms inspected_record_in_range
#assert_proof_axioms skip_only_has_no_output

end N9.ForwarderBatch
