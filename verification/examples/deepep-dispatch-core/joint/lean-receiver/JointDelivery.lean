import RDMADelivery

namespace JointReceiver.JointDelivery

open CommVerify.Readers

abbrev Links := Fin 2 → Fin 2 → RDMADelivery.State -- destination, source

def config (dst src : Fin 2) : RDMADelivery.Config :=
  ⟨Fixture.routedRecords src dst, 4, 2⟩

/-- Scheduler-visible sender effects. A coordinator advances head through
the shared credit component, not through a sender action. -/
inductive SenderOp where
  | acquire (ready : Nat)
  | issue
  | capture (source : List (Option Image))
  | visible
  | publish
  | local
  deriving Repr, DecidableEq

def SenderOp.actor : SenderOp → RDMADelivery.Actor
  | .acquire ready => .acquire ready
  | .issue => .issue
  | .capture source => .capture source
  | .visible => .visible
  | .publish => .publish
  | .local => .stutter

theorem SenderOp.head_framed {s t : RDMADelivery.State} {cfg : RDMADelivery.Config} {op : SenderOp}
    (edge : s.step cfg op.actor = some t) : s.head = t.head := by
  cases op
  all_goals simp only [SenderOp.actor, RDMADelivery.State.step] at edge
  all_goals try (split at edge <;> try contradiction)
  all_goals cases edge
  all_goals rfl

structure State where
  joint : JointCredit.State
  links : Links

inductive Action where
  | sender (dst src : Fin 2) (op : SenderOp)
  | forward (dst : Fin 2) (reader : Fin 8) (op : ForwardOp)
  | receive (dst : Fin 2) (reader : Fin 8) (op : ReceiveOp)
  | coordinate (dst src : Fin 2)
  | stutter

def initial : State :=
  ⟨JointCredit.initial, fun dst src => RDMADelivery.State.initial (config dst src)⟩

def setLink (links : Links) (dst src : Fin 2) (value : RDMADelivery.State) : Links :=
  fun d s => if d = dst ∧ s = src then value else links d s

def landingView (links : Links) (dst : Fin 2) : Landing :=
  ⟨(links dst 0).link, (links dst 1).link⟩

@[simp] theorem landing_link (links : Links) (dst src : Fin 2) :
    (landingView links dst).link src = (links dst src).link := by
  rcases source_cases src with rfl | rfl <;> simp [landingView, Landing.link]

namespace State

def delivered (s : State) (dst src : Fin 2) (next : RDMADelivery.State) : State :=
  let links := setLink s.links dst src next
  let view := JointCredit.transportView s.joint.credits dst (landingView links dst)
  let lanes := JointCredit.onDomain s.joint.lanes dst fun old => { old with landing := view }
  let joint := { s.joint with lanes := lanes }
  ⟨joint, links⟩

def step (s : State) : Action → Option State
  | .sender dst src op => do
    let next ← (s.links dst src).step (config dst src) op.actor
    return s.delivered dst src next
  | .forward dst r op => (s.joint.step (.forward dst r op)).map fun j => { s with joint := j }
  | .receive dst r op => (s.joint.step (.receive dst r op)).map fun j => { s with joint := j }
  | .coordinate dst src => do
    let joint ← s.joint.step (.coordinate dst src)
    let link ← (s.links dst src).step (config dst src) (.advanceHead (joint.credits dst src).head)
    return ⟨joint, setLink s.links dst src link⟩
  | .stutter => some s

/-- Residual producer interface. The only external conditions are the ready
limit/window from the packed prefix and exact source cells when capturing
the issued interval. Head, destination visibility, tail and receive
placement are proved from transitions. -/
def ProducerEdge (s : State) : Action → Prop
  | .sender dst src op => (s.links dst src).Available (config dst src) op.actor
  | _ => True

def Transition (s t : State) : Prop :=
  ∃ action, s.step action = some t ∧ s.ProducerEdge action

structure Sound (s : State) : Prop where
  joint : s.joint.Sound
  sender : ∀ dst src, (s.links dst src).Sound (config dst src)
  shared : ∀ dst r src, (s.joint.lanes dst r).landing.link src = (s.links dst src).link

theorem initial_sound : initial.Sound := by
  refine ⟨JointCredit.State.initial_sound, fun dst src => RDMADelivery.State.initial_sound _, ?_⟩
  intro dst r src
  rcases source_cases src with rfl | rfl <;>
    simp [initial, JointCredit.initial, JointState.initial, Fixture.config, Lane.initial, Landing.initial,
      Landing.link, RDMADelivery.State.initial, RDMADelivery.State.link, config]

private theorem stream_eq (dst src : Fin 2) (r : Fin 8) :
    (Fixture.config dst r).stream src = (config dst src).records := by
  rcases source_cases src with rfl | rfl <;> simp [Fixture.config, config, Inputs.stream]

private theorem sender_head {s : State} (hs : s.Sound) (dst src : Fin 2) :
    (s.links dst src).head = (s.joint.credits dst src).head := by
  have h := congrArg LinkView.head (hs.shared dst 0 src)
  exact h.symm.trans (hs.joint.heads dst src 0)

private theorem after_sender {s : State} {dst src : Fin 2} {op : SenderOp}
    {next : RDMADelivery.State} (hs : s.Sound)
    (given : s.ProducerEdge (.sender dst src op))
    (edge : (s.links dst src).step (config dst src) op.actor = some next) :
    (s.delivered dst src next).Sound := by
  let links := setLink s.links dst src next
  let landing := landingView links dst
  let view := JointCredit.transportView s.joint.credits dst landing
  let lanes := JointCredit.onDomain s.joint.lanes dst fun old => { old with landing := view }
  let joint := { s.joint with lanes := lanes }
  change (⟨joint, links⟩ : State).Sound
  obtain ⟨written, tailGrows, _⟩ := RDMADelivery.State.step_sound (by simp [config])
    (hs.sender dst src) given edge
  have capacities : ∀ d which, (links d which).Sound (config d which) := by
    intro d which
    by_cases chosen : d = dst ∧ which = src
    · obtain ⟨rfl,rfl⟩ := chosen
      simpa [links, setLink] using written
    · simpa [links, setLink, chosen] using hs.sender d which
  have sameHead : ∀ d which, (links d which).head = (s.joint.credits d which).head := by
    intro d which
    by_cases chosen : d = dst ∧ which = src
    · obtain ⟨rfl,rfl⟩ := chosen
      simpa [links, setLink, ← SenderOp.head_framed edge] using sender_head hs d which
    · simpa [links, setLink, chosen] using sender_head hs d which
  have viewEqual : ∀ which, view.link which = (links dst which).link := by
    intro which
    change (JointCredit.transportView s.joint.credits dst (landingView links dst)).link which = _
    rw [JointCredit.transport_link, landing_link, ← sameHead dst which]
    rfl
  have port : s.joint.DeliveryEdge (.transport dst landing) := by
    intro reader which
    change ((s.joint.lanes dst reader).landing.link which).published ≤ (view.link which).published ∧
      (view.link which).Live (Fixture.config dst reader) which
    rw [viewEqual, hs.shared]
    refine ⟨?_, ?_⟩
    · by_cases same : which = src
      · subst which
        simpa [links, setLink, RDMADelivery.State.link] using tailGrows
      · simp [links, setLink, same]
    · have values := RDMADelivery.State.view_live (capacities dst which)
      rw [LinkView.Live, stream_eq]
      exact values
  refine ⟨JointCredit.State.step_sound (action := .transport dst landing) hs.joint port rfl, capacities, ?_⟩
  intro d r which
  by_cases same : d = dst
  · subst d
    simpa [joint, lanes, JointCredit.onDomain] using viewEqual which
  · simpa [joint, lanes, JointCredit.onDomain, links, setLink, same] using hs.shared d r which

private theorem unchanged_transport {s : State} {j : JointCredit.State} (hs : s.Sound)
    (sound : j.Sound)
    (same : ∀ d r, (j.lanes d r).landing = (s.joint.lanes d r).landing) :
    ({ s with joint := j } : State).Sound := by
  refine ⟨sound, hs.sender, ?_⟩
  intro d r src
  simpa [same d r] using hs.shared d r src

private theorem after_coordinate {s : State} {dst src : Fin 2} {next : Credit 8} (hs : s.Sound)
    (scan : (s.joint.credits dst src).coordinate .minimum 2 (s.joint.credits dst src).currentObservation = some next) :
    ({ joint := {
         lanes := JointCredit.onDomain s.joint.lanes dst (fun old =>
           { old with landing := JointCredit.withHead old.landing src next.head })
         credits := JointCredit.updateCredit s.joint.credits dst src next }
       links := setLink s.links dst src { s.links dst src with head := next.head } } : State).Sound := by
  let joint : JointCredit.State := ⟨JointCredit.onDomain s.joint.lanes dst fun old =>
    { old with landing := JointCredit.withHead old.landing src next.head },
    JointCredit.updateCredit s.joint.credits dst src next⟩
  let current := s.links dst src
  let links := setLink s.links dst src { current with head := next.head }
  change (⟨joint, links⟩ : State).Sound
  have linkStep : s.joint.step (.coordinate dst src) = some joint := by
    simp [JointCredit.State.step, scan, joint]
  have healthy := JointCredit.State.step_sound (action := .coordinate dst src) hs.joint trivial linkStep
  obtain ⟨credit, grows⟩ := (hs.joint.scan dst src).coordinate (by decide : 0 < 2) scan
  have cursor := (hs.joint.lanes dst 0).forwarder.selector.cursorPublished src
  have shape : next.head ≤ current.published := by
    apply Nat.le_trans (credit.headBound 0)
    simpa [JointCredit.State.done, current, hs.shared dst 0 src, RDMADelivery.State.link] using cursor
  have advances : current.head ≤ next.head := by
    simpa [current, sender_head hs dst src] using grows
  have provider := (RDMADelivery.State.step_sound (action := .advanceHead next.head)
    (by simp [config]) (hs.sender dst src) ⟨advances, shape⟩ rfl).1
  refine ⟨healthy, ?_, ?_⟩
  · intro d which
    by_cases changed : d = dst ∧ which = src
    · obtain ⟨rfl,rfl⟩ := changed
      simpa [links, setLink, current] using provider
    · simpa [links, setLink, changed] using hs.sender d which
  · intro d r which
    by_cases same : d = dst
    · subst d
      by_cases own : which = src
      · subst which
        have prior := hs.shared dst r src
        simp [joint, JointCredit.onDomain, links, setLink, prior, current, RDMADelivery.State.link]
      · simpa [joint, JointCredit.onDomain, links, setLink, own] using hs.shared dst r which
    · simpa [joint, JointCredit.onDomain, links, setLink, same] using hs.shared d r which

theorem step_sound {s t : State} (hs : s.Sound) {action : Action}
    (given : s.ProducerEdge action) (edge : s.step action = some t) : t.Sound := by
  cases action with
  | sender dst src op =>
    cases physical : (s.links dst src).step (config dst src) op.actor with
    | none => simp [step, physical] at edge
    | some next =>
      simp [step, physical] at edge
      subst t
      exact after_sender hs given physical
  | forward dst r op =>
    simp only [step, JointCredit.State.step, Lane.step] at edge
    cases inner : (s.joint.lanes dst r).forwarder.step (Fixture.config dst r)
        (s.joint.lanes dst r).landing (s.joint.lanes dst r).receiver.head false op with
    | none => simp [inner] at edge
    | some f =>
      simp [inner] at edge
      subst t
      apply unchanged_transport hs
      · exact JointCredit.State.step_sound (action := .forward dst r op) hs.joint trivial
          (by simp [JointCredit.State.step, Lane.step, inner])
      · intro d rr
        by_cases changed : d = dst ∧ rr = r
        · obtain ⟨rfl,rfl⟩ := changed; simp [JointCredit.setLane]
        · simp [JointCredit.setLane, changed]
  | receive dst r op =>
    simp only [step, JointCredit.State.step, Lane.step] at edge
    cases inner : (s.joint.lanes dst r).receiver.step (Fixture.config dst r)
        (s.joint.lanes dst r).forwarder.peer .good op with
    | none => simp [inner] at edge
    | some recv =>
      simp [inner] at edge
      subst t
      apply unchanged_transport hs
      · exact JointCredit.State.step_sound (action := .receive dst r op) hs.joint trivial
          (by simp [JointCredit.State.step, Lane.step, inner])
      · intro d rr
        by_cases changed : d = dst ∧ rr = r
        · obtain ⟨rfl,rfl⟩ := changed; simp [JointCredit.setLane]
        · simp [JointCredit.setLane, changed]
  | coordinate dst src =>
    simp only [step, JointCredit.State.step] at edge
    cases scan : (s.joint.credits dst src).coordinate .minimum 2
        (s.joint.credits dst src).currentObservation with
    | none => simp [scan] at edge
    | some next =>
      simp [scan, RDMADelivery.State.step, JointCredit.updateCredit] at edge
      subst t
      exact after_coordinate hs scan
  | stutter =>
    cases edge
    exact hs

theorem reachable_sound {s : State} (reachable : CommVerify.Reachable Transition initial s) : s.Sound := by
  apply reachable.invariant initial_sound
  rintro _ _ ⟨action, edge, input⟩ hs
  exact step_sound hs input edge

theorem all_receiver_placements {s : State} (reachable : CommVerify.Reachable Transition initial s) :
    ∀ dst reader,
      (∀ entry ∈ (s.joint.lanes dst reader).receiver.book.entries,
        (orderedOutput (Fixture.config dst reader).wanted)[entry.2]? = some entry.1) ∧
      ((s.joint.lanes dst reader).receiver.book.entries.map Prod.snd).Nodup ∧
      (∀ (row : Nat) (img : Image), (s.joint.lanes dst reader).receiver.output[row]? = some (some img) →
        (orderedOutput (Fixture.config dst reader).wanted)[row]? = some img) := by
  intro dst reader
  have good := ((reachable_sound reachable).joint.lanes dst reader).receiver
  exact ⟨good.placement.placed, good.placement.unique, good.outputOnly⟩

theorem all_ready_outputs {s : State} (reachable : CommVerify.Reachable Transition initial s) :
    ∀ dst reader, (s.joint.lanes dst reader).receiver.ready = true →
      (s.joint.lanes dst reader).receiver.output = (orderedOutput (Fixture.config dst reader).wanted).map some ∧
      ((s.joint.lanes dst reader).receiver.book.entries.map Prod.snd).Nodup :=
  fun dst reader ready => Receiver.completed_output ((reachable_sound reachable).joint.lanes dst reader).receiver ready

#assert_proof_axioms reachable_sound
#assert_proof_axioms all_receiver_placements
#assert_proof_axioms all_ready_outputs

end State
end JointReceiver.JointDelivery
