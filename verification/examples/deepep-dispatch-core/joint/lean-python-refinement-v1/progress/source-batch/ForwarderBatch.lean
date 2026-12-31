import CommVerify.Readers.Reuse
import N9ForwarderBatchInputs

namespace N9.ForwarderBatch

structure Batch where
  source : Source
  ordinal : Nat
  limit : Nat
  sent : Nat
  deriving DecidableEq, Repr

def Batch.next (b : Batch) : Batch := { b with ordinal := b.ordinal + 1 }

/-- State of the selected record after the NVL tail increment and before
the full wait. The CUDA loop can shorten its own exclusive bound here. -/
def Batch.select (cfg : Inputs) (b : Batch) : Batch :=
  { b with sent := b.sent + 1,
           limit := if b.sent + 1 = cfg.nvlChunk then b.ordinal + program.cutAdvance else b.limit }

inductive Phase
  | outer
  | nvlRoom
  | poll
  | loop (batch : Batch)
  | route (batch : Batch)
  | waitCopy (batch : Batch)
  | publish
  | retired
  deriving DecidableEq, Repr

def setSource (f : Source → α) (src : Source) (value : α) : Source → α :=
  fun i => if i = src then value else f i

@[simp] theorem setSource_same (f : Source → α) (src : Source) (value : α) :
    setSource f src value src = value := by simp [setSource]

@[simp] theorem setSource_other (f : Source → α) (src i : Source) (value : α) (other : i ≠ src) :
    setSource f src value i = f i := by simp [setSource, other]

structure State where
  phase : Phase
  remaining : Source → Int
  rdmaHead : Source → Nat
  rdmaTail : Source → Nat
  lastPoll : Source
  nvlHead : Nat
  nvlTail : Nat
  nvlPublished : Nat
  lastBatchStore : Source → Option Nat
  retiredBit : Bool

/-- Point after accepted metadata and the coordinator's initialization barrier. -/
def initial (cfg : Inputs) : State :=
  { phase := .outer
    remaining := fun src => (cfg.metadata src).remaining
    rdmaHead := fun _ => program.rdmaHeadInit
    rdmaTail := fun _ => program.rdmaTailInit
    lastPoll := Fin.ofNat 2 cfg.owner.block
    nvlHead := program.nvlHeadInit
    nvlTail := program.nvlTailInit
    nvlPublished := 0
    lastBatchStore := fun _ => none
    retiredBit := program.retiredInit }

def State.reportValue (s : State) (src : Source) : Nat :=
  (s.lastBatchStore src).getD program.reportInit

def State.hasPending (s : State) : Prop := ∃ src, 0 < s.remaining src

instance (s : State) : Decidable s.hasPending := by
  unfold State.hasPending
  infer_instance

/-- Signed C++ expression `nvl_capacity - (cached_tail - cached_head) >= chunk`. -/
def State.hasNvlRoom (s : State) (cfg : Inputs) : Prop :=
  s.nvlTail + cfg.nvlChunk ≤ cfg.nvlCapacity + s.nvlHead

instance (s : State) (cfg : Inputs) : Decidable (s.hasNvlRoom cfg) := by
  unfold State.hasNvlRoom
  infer_instance

def State.candidate (s : State) : Source := Fin.ofNat 2 (s.lastPoll.val + program.sourceAdvance)

def State.readsRdmaTail (s : State) : Prop :=
  0 < s.remaining s.candidate ∧ s.rdmaHead s.candidate = s.rdmaTail s.candidate

/-- A sample stands for the result of the source-lane acquire load. An
admitted value is an absolute published prefix within the host stream. -/
def State.admitsPoll (s : State) (cfg : Inputs) : Option Nat → Prop
  | none => ¬ s.readsRdmaTail
  | some tail => s.readsRdmaTail ∧ tail ≤ cfg.total s.candidate

instance (s : State) (cfg : Inputs) (sample : Option Nat) : Decidable (s.admitsPoll cfg sample) := by
  cases sample <;> unfold State.admitsPoll State.readsRdmaTail <;> infer_instance

def State.polledTail (s : State) (sample : Option Nat) : Nat :=
  sample.getD (s.rdmaTail s.candidate)

def State.pollReady (s : State) (sample : Option Nat) : Prop :=
  0 < s.remaining s.candidate ∧ s.rdmaHead s.candidate < s.polledTail sample

instance (s : State) (sample : Option Nat) : Decidable (s.pollReady sample) := by
  unfold State.pollReady
  infer_instance

def State.polled (s : State) (sample : Option Nat) : State :=
  { s with
    lastPoll := s.candidate
    rdmaTail := setSource s.rdmaTail s.candidate (s.polledTail sample)
    phase := if s.pollReady sample then
      .loop ⟨s.candidate, s.rdmaHead s.candidate, s.polledTail sample, 0⟩
    else .poll }

def State.inspected (s : State) (b : Batch) : State :=
  { s with
    phase := .route b
    remaining := setSource s.remaining b.source (s.remaining b.source - program.debit) }

def State.selected (s : State) (cfg : Inputs) (b : Batch) : State :=
  { s with phase := .waitCopy (b.select cfg), nvlTail := s.nvlTail + 1 }

def State.reported (s : State) (b : Batch) : State :=
  { s with
    phase := .publish
    rdmaHead := setSource s.rdmaHead b.source b.limit
    lastBatchStore := setSource s.lastBatchStore b.source (some b.limit) }

inductive Event
  | enterOuterBody
  | readNvlHead (head : Nat)
  | hasNvlRoom
  | pollSource (source : Source) (sample : Option Nat)
  | inspect (source : Source) (ordinal slot mask : Nat)
  | skip (source : Source) (ordinal : Nat)
  | copyToNvl (source : Source) (ordinal slot : Nat)
  | fullWait (source : Source) (ordinal : Nat)
  | batchStore (address : ReportAddress) (tail : Nat)
  | publishNvl (tail : Nat)
  | retire (owner : Owner)
  deriving DecidableEq, Repr

/-- The recognized normal forwarder control flow. Failed spin iterations are
allowed and the timeout/trap path has no successful retirement in this relation.
Copy and full-wait success are external events for the selected branch. -/
inductive Step (cfg : Inputs) : State → Event → State → Prop
  | outer {s} (phase : s.phase = .outer) (pending : s.hasPending) :
      Step cfg s .enterOuterBody { s with phase := .nvlRoom }
  | readNvlHead {s head} (phase : s.phase = .nvlRoom) (waiting : ¬ s.hasNvlRoom cfg)
      (sample : head ≤ s.nvlPublished) :
      Step cfg s (.readNvlHead head) { s with nvlHead := head }
  | room {s} (phase : s.phase = .nvlRoom) (room : s.hasNvlRoom cfg) :
      Step cfg s .hasNvlRoom { s with phase := .poll }
  | poll {s sample} (phase : s.phase = .poll) (admitted : s.admitsPoll cfg sample) :
      Step cfg s (.pollSource s.candidate sample) (s.polled sample)
  | inspect {s b} (phase : s.phase = .loop b) (inBatch : b.ordinal < b.limit) :
      Step cfg s (.inspect b.source b.ordinal (b.ordinal % cfg.rdmaCapacity) (cfg.mask b.source b.ordinal))
        (s.inspected b)
  | skip {s b} (phase : s.phase = .route b) (mask : cfg.routed b.source b.ordinal = false) :
      Step cfg s (.skip b.source b.ordinal) { s with phase := .loop b.next }
  | copy {s b} (phase : s.phase = .route b) (mask : cfg.routed b.source b.ordinal = true) :
      Step cfg s (.copyToNvl b.source b.ordinal (s.nvlTail % cfg.nvlCapacity)) (s.selected cfg b)
  | waited {s b} (phase : s.phase = .waitCopy b) :
      Step cfg s (.fullWait b.source b.ordinal) { s with phase := .loop b.next }
  | report {s b} (phase : s.phase = .loop b) (endLoop : ¬ b.ordinal < b.limit) :
      Step cfg s (.batchStore (cfg.owner.report b.source) b.limit) (s.reported b)
  | publish {s} (phase : s.phase = .publish) :
      Step cfg s (.publishNvl s.nvlTail) { s with phase := .outer, nvlPublished := s.nvlTail }
  | retire {s} (phase : s.phase = .outer) (done : ¬ s.hasPending) :
      Step cfg s (.retire cfg.owner) { s with phase := .retired, retiredBit := true }

abbrev Frame := CommVerify.Readers.Reuse.Frame State Event

abbrev Run (cfg : Inputs) :=
  CommVerify.Readers.Reuse.Trace (Step cfg) (initial cfg)

abbrev Reached (cfg : Inputs) :=
  CommVerify.Reachable (fun before after => ∃ event, Step cfg before event after) (initial cfg)

end N9.ForwarderBatch
