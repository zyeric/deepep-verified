import SenderPacking

namespace JointSender.Composition

open JointReceiver

def packing (dst src : Fin 2) : JointSender.Config :=
  ⟨(JointDelivery.config dst src).records, (JointDelivery.config dst src).capacity⟩

theorem fixed_records (dst src : Fin 2) : (packing dst src).records.length = 8 :=
  (by decide : ∀ dst src : Fin 2, (packing dst src).records.length = 8) dst src

theorem fixed_capacity (dst src : Fin 2) : (packing dst src).capacity = 4 := rfl

abbrev Packers := Fin 2 → Fin 2 → JointSender.State

structure State where
  delivery : JointDelivery.State
  packers : Packers

inductive Transfer where
  | observe | issue | capture | visible | publish
  deriving Repr, DecidableEq

inductive Action where
  | warp (dst src : Fin 2) (w : Warp)
  | transfer (dst src : Fin 2) (op : Transfer)
  | coordinate (dst src : Fin 2)
  | forward (dst : Fin 2) (reader : Fin 8) (op : ForwardOp)
  | receive (dst : Fin 2) (reader : Fin 8) (op : ReceiveOp)
  | stutter
  deriving Repr, DecidableEq

def initial : State :=
  ⟨JointDelivery.initial, fun dst src => JointSender.State.initial (packing dst src)⟩

def setPacker (packers : Packers) (dst src : Fin 2) (next : JointSender.State) : Packers :=
  fun d s => if d = dst ∧ s = src then next else packers d s

namespace State

def head (s : State) (dst src : Fin 2) : Nat := (s.delivery.links dst src).head

def job (s : State) (dst src : Fin 2) (warp : Warp) : Option (Nat × Image) := do
  let q ← (s.packers dst src).ticket (packing dst src) warp
  let value ← (packing dst src).records[q]?
  return (q, value)

/-- The first pack for a token waits for all earlier participating domain
jobs and for credit in every domain participating in this same token. -/
def priorTokensDone (s : State) (src : Fin 2) (warp : Warp) (token : Nat) : Bool :=
  (List.finRange 2).all fun other =>
    match s.job other src warp with
    | none => true
    | some (ticket, img) => decide (¬(img.token < token ∨
      (img.token = token ∧ (packing other src).capacity ≤ ticket - s.head other src)))

/-- The cross-domain join for lock acquisition uses the physical pack
phase. Warps with no current job for this original token do not join. -/
def joined (s : State) (src : Fin 2) (warp : Warp) (token : Nat) : Bool :=
  (List.finRange 2).all fun other =>
    match s.job other src warp with
    | none => true
    | some (ticket, img) =>
      decide (¬(img.token = token ∧ ((s.packers other src).phase ticket).fields < 3))

def permitWarp (s : State) (dst src : Fin 2) (warp : Warp) : Bool :=
  match s.job dst src warp with
  | none => true
  | some (ticket, img) =>
    match (s.packers dst src).phase ticket with
    | .idle => s.priorTokensDone src warp img.token
    | .packed => s.joined src warp img.token
    | _ => true

def transport (s : State) (dst src : Fin 2) : Transfer → JointDelivery.SenderOp
  | .observe => .acquire (s.packers dst src).board.ready
  | .issue => .issue
  | .capture => .capture (s.packers dst src).source
  | .visible => .visible
  | .publish => .publish

def projectAction (s : State) : Action → JointDelivery.Action
  | .warp _ _ _ | .stutter => .stutter
  | .transfer dst src op => .sender dst src (s.transport dst src op)
  | .coordinate dst src => .coordinate dst src
  | .forward dst reader op => .forward dst reader op
  | .receive dst reader op => .receive dst reader op

/-- The two original producer premises do not occur in this executable
transition. Observe and capture see only this state's real sender fields. -/
def step (s : State) (mode : Mode) (action : Action) : Option State :=
  match action with
  | .warp dst src w =>
    if s.permitWarp dst src w then
      ((s.packers dst src).step (packing dst src) (s.head dst src) mode w).map fun next =>
        { s with packers := setPacker s.packers dst src next }
    else none
  | _ =>
    (s.delivery.step (s.projectAction action)).map fun next => { s with delivery := next }

structure Sound (s : State) : Prop where
  delivery : s.delivery.Sound
  packers : ∀ dst src, (s.packers dst src).Sound (packing dst src) (s.head dst src)
  seen : ∀ dst src, (s.delivery.links dst src).observed ≤ (s.packers dst src).board.ready

theorem initial_sound : initial.Sound :=
  ⟨JointDelivery.State.initial_sound, fun _ _ => JointSender.State.initial_sound _ _, fun _ _ => Nat.le_refl _⟩

theorem producer_edge {s : State} (hs : s.Sound) (action : Action) :
    s.delivery.ProducerEdge (s.projectAction action) := by
  cases action with
  | transfer dst src op =>
    cases op
    · exact JointSender.State.available_ready (hs.packers dst src)
    · trivial
    · exact JointSender.State.capture_available (hs.packers dst src) (hs.delivery.sender dst src)
        (hs.seen dst src) rfl rfl
    · trivial
    · trivial
  | warp | coordinate | forward | receive | stutter => trivial

private theorem warp_sound {s : State} (hs : s.Sound) {dst src : Fin 2} {w : Warp}
    {next : JointSender.State}
    (edge : (s.packers dst src).step (packing dst src) (s.head dst src) .good w = some next) :
    ({ s with packers := setPacker s.packers dst src next } : State).Sound := by
  have cap : 0 < (packing dst src).capacity := by simp [fixed_capacity]
  have short : (packing dst src).records.length < 32 := by simp [fixed_records]
  have ⟨headPub,pubVisible,visibleIssue,issueObserved,_,_⟩ := (hs.delivery.sender dst src).bounds
  have headReady : s.head dst src ≤ (s.packers dst src).board.ready :=
    Nat.le_trans headPub (Nat.le_trans pubVisible (Nat.le_trans visibleIssue (Nat.le_trans issueObserved (hs.seen dst src))))
  obtain ⟨after,grows⟩ := JointSender.State.step_sound (hs.packers dst src) cap short headReady edge
  refine ⟨hs.delivery, ?_, ?_⟩
  · intro d src0
    by_cases target : d = dst ∧ src0 = src
    · obtain ⟨rfl,rfl⟩ := target
      simpa [head, setPacker] using after
    · simpa [head, setPacker, target] using hs.packers d src0
  · intro d src0
    by_cases target : d = dst ∧ src0 = src
    · obtain ⟨rfl,rfl⟩ := target
      simpa [setPacker] using Nat.le_trans (hs.seen d src0) grows
    · simpa [setPacker, target] using hs.seen d src0

private theorem with_delivery {s : State} {next : JointDelivery.State} {action : Action}
    (hs : s.Sound) (edge : s.delivery.step (s.projectAction action) = some next)
    (heads : ∀ dst src, s.head dst src ≤ (next.links dst src).head)
    (obs : ∀ dst src, (next.links dst src).observed ≤ (s.packers dst src).board.ready) :
    ({ s with delivery := next } : State).Sound :=
  ⟨JointDelivery.State.step_sound hs.delivery (producer_edge hs action) edge,
    fun dst src => JointSender.State.head_progress (hs.packers dst src) (heads dst src), obs⟩

/-- Each transfer touches the named link alone. In the observe case the new
snapshot is this link's current board tail. The other four steps frame it. -/
private theorem transfer_observes {s : State} {dst src : Fin 2} {op : Transfer} {next : RDMADelivery.State}
    (old : (s.delivery.links dst src).observed ≤ (s.packers dst src).board.ready)
    (edge : (s.delivery.links dst src).step (JointDelivery.config dst src)
      (s.transport dst src op).actor = some next) :
    next.observed ≤ (s.packers dst src).board.ready := by
  cases op
  all_goals
    simp only [transport, JointDelivery.SenderOp.actor, RDMADelivery.State.step] at edge
    split at edge
    next ready =>
      cases edge
      first | exact old | exact Nat.le_refl _
    next _ => simp at edge

private theorem transfer_sound {s : State} (hs : s.Sound) {dst src : Fin 2} {op : Transfer}
    {next : JointDelivery.State} (edge : s.delivery.step (.sender dst src (s.transport dst src op)) = some next) :
    ({ s with delivery := next } : State).Sound := by
  have raw := edge
  cases h : (s.delivery.links dst src).step (JointDelivery.config dst src) (s.transport dst src op).actor with
  | none => simp [JointDelivery.State.step, h] at raw
  | some updated =>
    simp [JointDelivery.State.step, h] at raw
    subst next
    apply with_delivery (action := .transfer dst src op) hs edge
    · intro d a
      by_cases touched : d = dst ∧ a = src
      · obtain ⟨rfl,rfl⟩ := touched
        have k := JointDelivery.SenderOp.head_framed h
        simpa [head, JointDelivery.State.delivered, JointDelivery.setLink] using Nat.le_of_eq k
      · simp [head, JointDelivery.State.delivered, JointDelivery.setLink, touched]
    · intro d a
      by_cases touched : d = dst ∧ a = src
      · obtain ⟨rfl,rfl⟩ := touched
        have obs := transfer_observes (hs.seen d a) h
        simpa [JointDelivery.State.delivered, JointDelivery.setLink] using obs
      · simpa [JointDelivery.State.delivered, JointDelivery.setLink, touched] using hs.seen d a

private theorem credit_sound {s : State} (hs : s.Sound) {dst src : Fin 2}
    {next : JointDelivery.State} (edge : s.delivery.step (.coordinate dst src) = some next) :
    ({ s with delivery := next } : State).Sound := by
  let c := s.delivery.joint.credits dst src
  have raw := edge
  cases h : (s.delivery.joint.credits dst src).coordinate .minimum 2
      (s.delivery.joint.credits dst src).currentObservation with
  | none =>
    simp [JointDelivery.State.step, JointCredit.State.step, h] at raw
  | some updated =>
    simp [JointDelivery.State.step, JointCredit.State.step, RDMADelivery.State.step, JointCredit.updateCredit, h] at raw
    subst next
    apply with_delivery (action := .coordinate dst src) hs edge
    · intro d a
      by_cases touched : d = dst ∧ a = src
      · obtain ⟨rfl,rfl⟩ := touched
        have oldHead : s.head d a = c.head :=
          (congrArg LinkView.head (hs.delivery.shared d 0 a)).symm.trans
            (hs.delivery.joint.heads d a 0)
        have g := ((hs.delivery.joint.scan d a).coordinate (by decide : 0 < 2) h).2
        simpa [head, JointDelivery.setLink] using Nat.le_trans (Nat.le_of_eq oldHead) g
      · simp [head, JointDelivery.setLink, touched]
    · intro d a
      by_cases touched : d = dst ∧ a = src
      · obtain ⟨rfl,rfl⟩ := touched
        simpa [JointDelivery.setLink] using hs.seen d a
      · simpa [JointDelivery.setLink, touched] using hs.seen d a

private theorem unchanged_links {s : State} {next : JointDelivery.State} {action : Action}
    (hs : s.Sound) (edge : s.delivery.step (s.projectAction action) = some next)
    (frame : next.links = s.delivery.links) :
    ({ s with delivery := next } : State).Sound := by
  apply with_delivery hs edge
  · intro dst src; simp [frame, head]
  · intro dst src; simpa [frame] using hs.seen dst src

/-- One arbitrary enabled scheduled step preserves the composed invariant
and realizes a step in the frozen conditional receiver system. -/
theorem step_sound {s t : State} {action : Action} (hs : s.Sound)
    (edge : s.step .good action = some t) :
    t.Sound ∧ JointDelivery.State.Transition s.delivery t.delivery := by
  refine ⟨?_, ⟨s.projectAction action, ?_, producer_edge hs action⟩⟩
  · cases action with
    | warp dst src w =>
      simp only [step] at edge
      split at edge
      next allowed =>
        cases e : (s.packers dst src).step (packing dst src) (s.head dst src) .good w with
        | none => simp [e] at edge
        | some next =>
          simp [e] at edge
          subst t
          exact warp_sound hs e
      next _ => simp at edge
    | transfer dst src op =>
      simp only [step, projectAction] at edge
      cases e : s.delivery.step (.sender dst src (s.transport dst src op)) with
      | none => simp [e] at edge
      | some next => simp [e] at edge; subst t; exact transfer_sound hs e
    | coordinate dst src =>
      simp only [step, projectAction] at edge
      cases e : s.delivery.step (.coordinate dst src) with
      | none => simp [e] at edge
      | some next => simp [e] at edge; subst t; exact credit_sound hs e
    | forward dst reader op =>
      simp only [step, projectAction] at edge
      cases e : s.delivery.step (.forward dst reader op) with
      | none => simp [e] at edge
      | some next =>
        simp [e] at edge
        subst t
        apply unchanged_links (action := .forward dst reader op) hs e
        cases u : s.delivery.joint.step (.forward dst reader op) <;>
          simp [JointDelivery.State.step, u] at e
        subst next
        rfl
    | receive dst reader op =>
      simp only [step, projectAction] at edge
      cases e : s.delivery.step (.receive dst reader op) with
      | none => simp [e] at edge
      | some next =>
        simp [e] at edge
        subst t
        apply unchanged_links (action := .receive dst reader op) hs e
        cases u : s.delivery.joint.step (.receive dst reader op) <;>
          simp [JointDelivery.State.step, u] at e
        subst next
        rfl
    | stutter =>
      simp [step, projectAction, JointDelivery.State.step] at edge
      subst t
      exact hs
  · cases action
    case warp dst src w =>
      simp only [step] at edge
      split at edge
      next allowed =>
        cases e : (s.packers dst src).step (packing dst src) (s.head dst src) .good w <;> simp [e] at edge
        subst t
        rfl
      next _ => simp at edge
    all_goals
      have projected := congrArg (Option.map State.delivery) edge
      simpa [step, Function.comp_def, Option.map_map] using projected

def Transition (s t : State) : Prop :=
  CommVerify.Scheduled (fun action state => state.step .good action) s t

theorem reachable_sound {s : State} (reached : CommVerify.Reachable Transition initial s) :
    s.Sound ∧ CommVerify.Reachable JointDelivery.State.Transition JointDelivery.initial s.delivery := by
  induction reached with
  | initial => exact ⟨initial_sound, .initial⟩
  | step _ edge ih =>
    obtain ⟨op, tick⟩ := edge
    have healthy := step_sound ih.1 tick
    exact ⟨healthy.1, ih.2.step healthy.2⟩

theorem all_producer_ready {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst src, let p := s.packers dst src
      (∀ q, q < p.board.ready → p.Packed q) ∧
      (s.delivery.links dst src).observed ≤ p.board.ready ∧
      p.board.ready ≤ (packing dst src).records.length ∧
      p.board.ready ≤ s.head dst src + (packing dst src).capacity := by
  intro dst src
  have hs := (reachable_sound reached).1
  exact ⟨JointSender.State.packed_through_ready (hs.packers dst src), hs.seen dst src,
    JointSender.State.available_ready (hs.packers dst src)⟩

/-- The actual source buffer has all three fields of the current generation
at every ticket in the capture interval of any reachable composed state. -/
theorem all_source_slots {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst src q, (s.delivery.links dst src).published ≤ q → q < (s.delivery.links dst src).issued →
      ∃ img, (packing dst src).records[q]? = some img ∧
        (s.packers dst src).read (packing dst src) q = Cell.expected .packed img := by
  intro dst src q lo hi
  have hs := (reachable_sound reached).1
  have ⟨headPub, _, _, issueObserved, _, _⟩ := (hs.delivery.sender dst src).bounds
  have ready := Nat.lt_of_lt_of_le hi (Nat.le_trans issueObserved (hs.seen dst src))
  exact JointSender.State.packed_cell (hs.packers dst src)
    (JointSender.State.packed_through_ready (hs.packers dst src) q ready) (Nat.le_trans headPub lo)

theorem all_receiver_placements {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst reader,
      (∀ entry ∈ (s.delivery.joint.lanes dst reader).receiver.book.entries,
        (orderedOutput (Fixture.config dst reader).wanted)[entry.2]? = some entry.1) ∧
      ((s.delivery.joint.lanes dst reader).receiver.book.entries.map Prod.snd).Nodup ∧
      (∀ (row : Nat) (img : Image), (s.delivery.joint.lanes dst reader).receiver.output[row]? = some (some img) →
        (orderedOutput (Fixture.config dst reader).wanted)[row]? = some img) :=
  JointDelivery.State.all_receiver_placements (reachable_sound reached).2

theorem all_ready_outputs {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst reader, (s.delivery.joint.lanes dst reader).receiver.ready = true →
      (s.delivery.joint.lanes dst reader).receiver.output = (orderedOutput (Fixture.config dst reader).wanted).map some ∧
      ((s.delivery.joint.lanes dst reader).receiver.book.entries.map Prod.snd).Nodup :=
  JointDelivery.State.all_ready_outputs (reachable_sound reached).2

theorem replay_reachable {actions : List Action} {s : State}
    (executed : CommVerify.replay (fun action state => state.step .good action) actions initial = some s) :
    CommVerify.Reachable Transition initial s :=
  CommVerify.replay_reachable (fun action (state : State) => state.step .good action) .initial executed

#assert_proof_axioms producer_edge
#assert_proof_axioms reachable_sound
#assert_proof_axioms all_producer_ready
#assert_proof_axioms all_source_slots
#assert_proof_axioms all_receiver_placements
#assert_proof_axioms all_ready_outputs
#assert_proof_axioms replay_reachable

end State
end JointSender.Composition
