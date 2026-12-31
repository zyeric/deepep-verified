import ForwarderToPeer

namespace JointReceiver

structure Lane where
  landing : Landing
  forwarder : Forwarder
  receiver : Receiver
  deriving Repr, DecidableEq

inductive LaneOp where
  | forward (op : ForwardOp)
  | receive (op : ReceiveOp)
  | landing (snapshot : Landing)
  | stutter
  deriving Repr, DecidableEq

structure Variant where
  place : PlaceMode := .good
  publishRead : Bool := false
  deriving Repr, DecidableEq

namespace Lane

def initial (cfg : Inputs) : Lane :=
  ⟨Landing.initial cfg, Forwarder.initial cfg, Receiver.initial cfg⟩

def step (s : Lane) (cfg : Inputs) (variant : Variant) : LaneOp → Option Lane
  | .forward op =>
    (s.forwarder.step cfg s.landing s.receiver.head variant.publishRead op).map fun f =>
      { s with forwarder := f }
  | .receive op =>
    (s.receiver.step cfg s.forwarder.peer variant.place op).map fun r =>
      { s with receiver := r }
  | .landing snapshot => some { s with landing := snapshot }
  | .stutter => some s

/-- This contract is checked separately from the executable observation.
An RDMA provider must publish a monotonically growing tail, expose the
correct cells on the live interval, and keep credit below each forwarder's
cursor. No input validity condition mentions receiver metadata or output. -/
def InputEdge (s : Lane) (cfg : Inputs) : LaneOp → Prop
  | .landing snapshot =>
    s.forwarder.selection.Provider cfg snapshot ∧
    ∀ src, (s.landing.link src).published ≤ (snapshot.link src).published
  | _ => True

def Transition (cfg : Inputs) (before after : Lane) : Prop :=
  ∃ action, before.step cfg {} action = some after ∧ before.InputEdge cfg action

structure Sound (s : Lane) (cfg : Inputs) : Prop where
  provider : s.forwarder.selection.Provider cfg s.landing
  forwarder : s.forwarder.Sound cfg s.landing s.receiver.head
  receiver : s.receiver.Sound cfg s.forwarder.pipe.published s.forwarder.selection.records

theorem initial_sound (cfg : Inputs) : (initial cfg).Sound cfg :=
  ⟨Selector.initial_provider cfg, Forwarder.initial_sound cfg, Receiver.initial_sound cfg⟩

theorem step_sound {s t : Lane} {cfg : Inputs} {op : LaneOp} (well : cfg.WellFormed)
    (hs : s.Sound cfg) (input : s.InputEdge cfg op) (edge : s.step cfg {} op = some t) :
    t.Sound cfg := by
  cases op with
  | stutter =>
    cases edge
    exact hs
  | landing snapshot =>
    cases edge
    exact ⟨input.1, Forwarder.landing_refresh hs.forwarder input.2, hs.receiver⟩
  | forward action =>
    simp only [step] at edge
    cases fwd : s.forwarder.step cfg s.landing s.receiver.head false action with
    | none => simp [fwd] at edge
    | some f =>
      simp only [fwd, Option.map_some, Option.some.injEq] at edge
      subst t
      obtain ⟨newForward, advances⟩ := Forwarder.step_sound hs.forwarder well hs.provider fwd
      exact ⟨⟨hs.provider.live, fun src => Nat.le_trans (hs.provider.head src) (advances.cursor src)⟩,
        newForward, Receiver.refresh hs.receiver advances.pub advances.records⟩
  | receive action =>
    simp only [step] at edge
    cases recv : s.receiver.step cfg s.forwarder.peer .good action with
    | none => simp [recv] at edge
    | some r =>
      simp only [recv, Option.map_some, Option.some.injEq] at edge
      subst t
      have healthy := Receiver.step_sound hs.receiver hs.forwarder.peerLive
        (Selector.sources_prefix hs.forwarder.selector) recv
      exact ⟨hs.provider, Forwarder.head_refresh hs.forwarder (Receiver.head_monotone recv)
        (Receiver.head_published healthy.counters), healthy⟩

theorem reachable_sound {cfg : Inputs} (well : cfg.WellFormed) {s : Lane}
    (reachable : CommVerify.Reachable (Transition cfg) (initial cfg) s) : s.Sound cfg := by
  apply reachable.invariant (initial_sound cfg)
  rintro a b ⟨op, step, input⟩ h
  exact step_sound well h input step

theorem receiver_placement {cfg : Inputs} (well : cfg.WellFormed) {s : Lane}
    (reachable : CommVerify.Reachable (Transition cfg) (initial cfg) s) :
    (∀ entry ∈ s.receiver.book.entries, (orderedOutput cfg.wanted)[entry.2]? = some entry.1) ∧
    (s.receiver.book.entries.map Prod.snd).Nodup ∧
    (∀ (row : Nat) (img : Image), s.receiver.output[row]? = some (some img) →
      (orderedOutput cfg.wanted)[row]? = some img) := by
  have sound := (reachable_sound well reachable).receiver
  exact ⟨sound.placement.placed, sound.placement.unique, sound.outputOnly⟩

theorem output_complete {cfg : Inputs} (well : cfg.WellFormed) {s : Lane}
    (reachable : CommVerify.Reachable (Transition cfg) (initial cfg) s)
    (ready : s.receiver.ready = true) :
    s.receiver.output = (orderedOutput cfg.wanted).map some ∧
    (s.receiver.book.entries.map Prod.snd).Nodup :=
  Receiver.completed_output (reachable_sound well reachable).receiver ready

#assert_proof_axioms reachable_sound
#assert_proof_axioms receiver_placement
#assert_proof_axioms output_complete
end Lane

/-- The role rows in the fixed invocation are two destination domains and
eight NVL readers per domain. Each row has its own merge, peer ring and
receiver. A source publication or head change refreshes all eight views of
the destination's pair of RDMA links. -/
abbrev JointState := Fin 2 → Fin 8 → Lane

inductive JointOp where
  | forward (dst : Fin 2) (reader : Fin 8) (op : ForwardOp)
  | receive (dst : Fin 2) (reader : Fin 8) (op : ReceiveOp)
  | link (dst : Fin 2) (snapshot : Landing)
  | stutter
  deriving Repr, DecidableEq

def JointOp.forLane (action : JointOp) (dst : Fin 2) (reader : Fin 8) : LaneOp :=
  match action with
  | .forward d r op => if d = dst ∧ r = reader then .forward op else .stutter
  | .receive d r op => if d = dst ∧ r = reader then .receive op else .stutter
  | .link d snapshot => if d = dst then .landing snapshot else .stutter
  | .stutter => .stutter

namespace JointState
def initial (cfg : Fin 2 → Fin 8 → Inputs) : JointState :=
  fun dst reader => Lane.initial (cfg dst reader)

def Transition (cfg : Fin 2 → Fin 8 → Inputs) (before after : JointState) : Prop :=
  ∃ action : JointOp, ∀ dst reader, let op := action.forLane dst reader
    (before dst reader).step (cfg dst reader) {} op = some (after dst reader) ∧
    (before dst reader).InputEdge (cfg dst reader) op

theorem projection {cfg : Fin 2 → Fin 8 → Inputs} {s : JointState}
    (reachable : CommVerify.Reachable (Transition cfg) (initial cfg) s)
    (dst : Fin 2) (r : Fin 8) :
    CommVerify.Reachable (Lane.Transition (cfg dst r)) (Lane.initial (cfg dst r)) (s dst r) := by
  induction reachable with
  | initial => exact .initial
  | step _ step ih =>
    obtain ⟨action, facts⟩ := step
    exact ih.step ⟨action.forLane dst r, facts dst r⟩

theorem all_receiver_placements {cfg : Fin 2 → Fin 8 → Inputs} {s : JointState}
    (well : ∀ dst r, (cfg dst r).WellFormed)
    (reachable : CommVerify.Reachable (Transition cfg) (initial cfg) s) :
    ∀ dst r,
      (∀ entry ∈ (s dst r).receiver.book.entries,
        (orderedOutput (cfg dst r).wanted)[entry.2]? = some entry.1) ∧
      ((s dst r).receiver.book.entries.map Prod.snd).Nodup ∧
      (∀ (row : Nat) (img : Image), (s dst r).receiver.output[row]? = some (some img) →
        (orderedOutput (cfg dst r).wanted)[row]? = some img) :=
  fun dst r => Lane.receiver_placement (well dst r) (projection reachable dst r)

theorem all_ready_outputs {cfg : Fin 2 → Fin 8 → Inputs} {s : JointState}
    (well : ∀ dst r, (cfg dst r).WellFormed)
    (reachable : CommVerify.Reachable (Transition cfg) (initial cfg) s) :
    ∀ dst r, (s dst r).receiver.ready = true →
      (s dst r).receiver.output = (orderedOutput (cfg dst r).wanted).map some ∧
      ((s dst r).receiver.book.entries.map Prod.snd).Nodup :=
  fun dst r => Lane.output_complete (well dst r) (projection reachable dst r)

#assert_proof_axioms projection
#assert_proof_axioms all_receiver_placements
#assert_proof_axioms all_ready_outputs

end JointState
end JointReceiver
