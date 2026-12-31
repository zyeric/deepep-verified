import ForwarderBatchCoherence
import ForwarderBatchNvl

namespace N9.ForwarderBatch

open CommVerify.Readers.Reuse (Trace)

/-- Chosen fixed, absolute RDMA publication prefixes for one local suffix. -/
structure PublicationWindow (cfg : Inputs) where
  tail : Source → Nat
  bounded : ∀ src, tail src ≤ cfg.total src

def PublicationWindow.full (cfg : Inputs) : PublicationWindow cfg :=
  ⟨cfg.total, fun _ => Nat.le_refl _⟩

/-- External availability at a source cut. These predicates represent
premises supplied by endpoint service, outside the owner loop. -/
structure Service where
  observeRdmaTail : State → Source → Nat → Prop
  observeNvlHead : State → Nat → Prop
  readRecord : State → Source → Nat → Prop
  copyRecord : State → Source → Nat → Prop
  completeCopy : State → Source → Nat → Prop

def Service.permits (service : Service) (s : State) : Event → Prop
  | .pollSource src (some tail) => service.observeRdmaTail s src tail
  | .readNvlHead head => service.observeNvlHead s head
  | .inspect src ordinal _ _ => service.readRecord s src ordinal
  | .copyToNvl src ordinal _ => service.copyRecord s src ordinal
  | .fullWait src ordinal => service.completeCopy s src ordinal
  | _ => True

def PublicationWindow.exactSamples {cfg : Inputs} (w : PublicationWindow cfg) (s : State) :
    Event → Prop
  | .pollSource src (some tail) => tail = w.tail src
  | .readNvlHead head => head = s.nvlPublished
  | _ => True

/-- The current cut is reached, the acquisition cache is healthy and each
cached tail belongs to the supplied publication window. Heads only grow. -/
structure PublicationWindow.Scope {cfg : Inputs} (w : PublicationWindow cfg)
    (start s : State) : Prop where
  reached : Reached cfg s
  healthy : s.cacheHealthy
  within : ∀ src, s.rdmaTail src ≤ w.tail src
  fromCut : ∀ src, start.rdmaHead src ≤ s.rdmaHead src

/-- A settled window has issued the matching report for each column and
published any last batch. With zero remaining input the warp must retire. -/
structure PublicationWindow.Drained {cfg : Inputs} (w : PublicationWindow cfg) (s : State) : Prop where
  heads : ∀ src, s.rdmaHead src = w.tail src
  tails : ∀ src, s.rdmaTail src = w.tail src
  notPublishing : s.phase ≠ .publish
  pendingOrRetired : s.hasPending ∨ s.phase = .retired

/-- Recovery premises for the chosen finite environment. An NVL load can
observe full peer consumption through the owner's current public tail.
A blocked read or transfer may become available before the chosen step. -/
structure PublicationWindow.Ready {cfg : Inputs} (w : PublicationWindow cfg) (start : State)
    (service : Service) : Prop where
  rdma {s} : w.Scope start s → s.phase = .poll → s.readsRdmaTail →
    service.observeRdmaTail s s.candidate (w.tail s.candidate)
  nvl {s} : w.Scope start s → s.phase = .nvlRoom → ¬ s.hasNvlRoom cfg →
    service.observeNvlHead s s.nvlPublished
  read {s b} : w.Scope start s → s.phase = .loop b → b.ordinal < b.limit →
    service.readRecord s b.source b.ordinal
  copy {s b} : w.Scope start s → s.phase = .route b → cfg.routed b.source b.ordinal = true →
    s.nvlTail < cfg.nvlCapacity + s.nvlHead → service.copyRecord s b.source b.ordinal
  fullWait {s b} : w.Scope start s → s.phase = .waitCopy b → service.completeCopy s b.source b.ordinal

/-- Every selected transition is still an original source step. The extra
conjuncts record the samples and completions the chosen schedule uses. -/
def PublicationWindow.ServedStep {cfg : Inputs} (w : PublicationWindow cfg) (service : Service)
    (s : State) (event : Event) (t : State) : Prop :=
  Step cfg s event t ∧ w.exactSamples s event ∧ service.permits s event

abbrev ServedContinuation {cfg : Inputs} (w : PublicationWindow cfg) (service : Service) :=
  fun (start final : State) (frames : List Frame) => Trace (w.ServedStep service) start final frames

theorem ServedContinuation.original {cfg : Inputs} {w : PublicationWindow cfg} {service : Service}
    {start final : State} {frames : List Frame}
    (trace : ServedContinuation w service start final frames) : Continuation cfg start final frames := by
  induction trace with
  | initial => exact .initial
  | append _ edge ih => exact ih.append edge.1

theorem ServedContinuation.permitted_at {cfg : Inputs} {w : PublicationWindow cfg} {service : Service}
    {start final : State} {frames : List Frame} (trace : ServedContinuation w service start final frames)
    (i : Fin frames.length) :
    w.exactSamples (frames.get i).before (frames.get i).action ∧
      service.permits (frames.get i).before (frames.get i).action :=
  (Trace.edge_at trace i).2

theorem PublicationWindow.Scope.step {cfg : Inputs} {w : PublicationWindow cfg}
    {start s t : State} {event : Event}
    (scope : w.Scope start s) (edge : Step cfg s event t) (sampled : w.exactSamples s event) :
    w.Scope start t := by
  have inv := reached_invariant scope.reached
  refine ⟨scope.reached.step ⟨event, edge⟩, healthy_step inv edge scope.healthy ?_, ?_, ?_⟩
  · cases event with
    | pollSource src sample =>
      cases sample with
      | none => trivial
      | some tail =>
        change tail = w.tail src at sampled
        change s.rdmaTail src ≤ tail
        rw [sampled]
        exact scope.within src
    | enterOuterBody | readNvlHead | hasNvlRoom | inspect | skip | copyToNvl | fullWait
      | batchStore | publishNvl | retire => trivial
  · intro src
    cases edge with
    | @poll sample _ _ =>
      by_cases chosen : src = s.candidate
      · subst src
        cases sample with
        | none => simpa [State.polled, State.polledTail] using scope.within s.candidate
        | some tail =>
          change tail = w.tail s.candidate at sampled
          simp [State.polled, State.polledTail, sampled]
      · simpa [State.polled, chosen] using scope.within src
    | outer | readNvlHead | room | inspect | skip | copy | waited | report | publish | retire =>
      exact scope.within src
  · intro src
    exact Nat.le_trans (scope.fromCut src) (head_step_le inv edge src)

theorem PublicationWindow.Scope.inspected_le {cfg : Inputs} {w : PublicationWindow cfg} {start s : State}
    (scope : w.Scope start s) (src : Source) : s.inspectedPrefix src ≤ w.tail src := by
  have inv := reached_invariant scope.reached
  have cached := Nat.le_trans (scope.healthy src) (scope.within src)
  cases phase : s.phase with
  | loop b =>
    have bounded : BatchBounds s b 0 := by
      simpa [State.batchBounds, phase] using inv.bounds
    have domain := Nat.le_trans bounded.fromTail (scope.within b.source)
    simp [State.inspectedPrefix, phase]
    split
    · subst src
      have := bounded.cursor
      omega
    · exact cached
  | route b | waitCopy b =>
    have bounded : BatchBounds s b 1 := by
      simpa [State.batchBounds, phase] using inv.bounds
    simp [State.inspectedPrefix, phase]
    split
    · subst src
      exact Nat.le_trans bounded.cursor (Nat.le_trans bounded.fromTail (scope.within b.source))
    · exact cached
  | outer | nvlRoom | poll | publish | retired =>
    simpa [State.inspectedPrefix, phase] using cached

theorem PublicationWindow.Scope.tails_at_heads {cfg : Inputs} {w : PublicationWindow cfg}
    {start s : State} (scope : w.Scope start s) (heads : ∀ src, s.rdmaHead src = w.tail src) :
    ∀ src, s.rdmaTail src = w.tail src := by
  intro src
  exact Nat.le_antisymm (scope.within src) (heads src ▸ scope.healthy src)

theorem ServedContinuation.scope {cfg : Inputs} {w : PublicationWindow cfg} {service : Service}
    {origin start final : State} {frames : List Frame}
    (trace : ServedContinuation w service start final frames) (before : w.Scope origin start) :
    w.Scope origin final := by
  induction trace with
  | initial => exact before
  | append prior edge ih => exact ih.step edge.1 edge.2.1

/-- The unrestricted source abstraction admits all external completions
already represented in its original Step constructors. -/
def Service.abstract : Service where
  observeRdmaTail := fun _ _ _ => True
  observeNvlHead := fun _ _ => True
  readRecord := fun _ _ _ => True
  copyRecord := fun _ _ _ => True
  completeCopy := fun _ _ _ => True

theorem PublicationWindow.abstract_ready {cfg : Inputs} (w : PublicationWindow cfg) (start : State) :
    w.Ready start Service.abstract :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ => trivial⟩

/-- A local environment with a fixed publication window and a resident
absolute-ordinal interval. A chosen transfer may run to its full wait. -/
def PublicationWindow.residentService {cfg : Inputs} (w : PublicationWindow cfg) : Service where
  observeRdmaTail := fun _ src value => value = w.tail src
  observeNvlHead := fun s value => value = s.nvlPublished
  readRecord := fun _ src ordinal => ordinal < w.tail src ∧ w.tail src ≤ ordinal + cfg.rdmaCapacity
  copyRecord := fun s src ordinal =>
    ordinal < w.tail src ∧ w.tail src ≤ ordinal + cfg.rdmaCapacity ∧
      s.nvlTail < cfg.nvlCapacity + s.nvlHead
  completeCopy := fun _ _ _ => True

/-- Fitting the window in the ring at the starting committed heads is
enough for the ordinal checks throughout the selected continuation. -/
theorem PublicationWindow.resident_ready {cfg : Inputs} {w : PublicationWindow cfg} {start : State}
    (fits : ∀ src, w.tail src ≤ start.rdmaHead src + cfg.rdmaCapacity) :
    w.Ready start w.residentService := by
  have record {s b} {inFlight : Nat} (scope : w.Scope start s)
      (batch : BatchBounds s b inFlight) (inside : b.ordinal < b.limit) :
      b.ordinal < w.tail b.source ∧ w.tail b.source ≤ b.ordinal + cfg.rdmaCapacity := by
    have endBound := Nat.le_trans batch.fromTail (scope.within b.source)
    have first := Nat.le_trans (scope.fromCut b.source) batch.fromHead
    have fits := fits b.source
    omega
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, fun _ _ => trivial⟩
  · intro s b scope phase inside
    have batch : BatchBounds s b 0 := by
      simpa [State.batchBounds, phase] using (reached_invariant scope.reached).bounds
    exact record scope batch inside
  · intro s b scope phase _ room
    have batch : BatchBounds s b 1 := by
      simpa [State.batchBounds, phase] using (reached_invariant scope.reached).bounds
    obtain ⟨inside, retained⟩ := record scope batch batch.cursor
    exact ⟨inside, retained, room⟩

#assert_proof_axioms ServedContinuation.original
#assert_proof_axioms ServedContinuation.permitted_at
#assert_proof_axioms PublicationWindow.Scope.step
#assert_proof_axioms PublicationWindow.resident_ready

end N9.ForwarderBatch
