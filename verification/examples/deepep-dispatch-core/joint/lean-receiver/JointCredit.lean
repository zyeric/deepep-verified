import JointFixture

namespace JointReceiver.JointCredit

open CommVerify.Readers
open CommVerify.Completion

abbrev Credits := Fin 2 → Fin 2 → Credit 8 -- domain, source

structure State where
  lanes : JointState
  credits : Credits

inductive Action where
  | forward (dst : Fin 2) (reader : Fin 8) (op : ForwardOp)
  | receive (dst : Fin 2) (reader : Fin 8) (op : ReceiveOp)
  | coordinate (dst src : Fin 2)
  | transport (dst : Fin 2) (snapshot : Landing)
  | stutter

def initial : State :=
  ⟨JointState.initial Fixture.config, fun _ _ => {}⟩

def setLane (joint : JointState) (dst : Fin 2) (reader : Fin 8) (next : Lane) : JointState :=
  fun d r => if d = dst ∧ r = reader then next else joint d r

def onDomain (joint : JointState) (dst : Fin 2) (update : Lane → Lane) : JointState :=
  fun d r => if d = dst then update (joint d r) else joint d r

def updateCredit (credits : Credits) (dst src : Fin 2) (next : Credit 8) : Credits :=
  fun d s => if d = dst ∧ s = src then next else credits d s

def withHead (landing : Landing) (src : Fin 2) (head : Nat) : Landing :=
  if src = 0 then { landing with fromZero := { landing.fromZero with head := head } }
  else { landing with fromOne := { landing.fromOne with head := head } }

@[simp] theorem withHead_link (landing : Landing) (src which : Fin 2) (head : Nat) :
    (withHead landing src head).link which =
      { landing.link which with head := if which = src then head else (landing.link which).head } := by
  rcases source_cases src with rfl | rfl <;> rcases source_cases which with rfl | rfl <;>
    simp [withHead, Landing.link]

def transportView (credits : Credits) (dst : Fin 2) (snapshot : Landing) : Landing :=
  ⟨{ snapshot.fromZero with head := (credits dst 0).head },
    { snapshot.fromOne with head := (credits dst 1).head }⟩

@[simp] theorem transport_link (credits : Credits) (dst : Fin 2) (snapshot : Landing) (src : Fin 2) :
    (transportView credits dst snapshot).link src = { snapshot.link src with head := (credits dst src).head } := by
  rcases source_cases src with rfl | rfl <;> simp [transportView, Landing.link]

/-- `report` or `retire` updates the same reader entry on both source links.
The current forwarder state also carries those two fields. On all other
forwarder actions the entries are equal and this update has no effect. -/
def reflectReader (credit : Credit 8) (reader : Fin 8) (f : Forwarder) (src : Fin 2) : Credit 8 :=
  { credit with
    reported := bind credit.reported reader (f.reported.get src)
    retired := bind credit.retired reader f.retired }

namespace State

def step (s : State) : Action → Option State
  | .forward dst reader action =>
    let old := s.lanes dst reader
    (old.step (Fixture.config dst reader) {} (.forward action)).map fun next =>
      { lanes := setLane s.lanes dst reader next
        credits := fun d src => if d = dst then reflectReader (s.credits d src) reader next.forwarder src
                                  else s.credits d src }
  | .receive dst reader action =>
    (s.lanes dst reader |>.step (Fixture.config dst reader) {} (.receive action)).map fun next =>
      { s with lanes := setLane s.lanes dst reader next }
  | .coordinate dst src =>
    let old := s.credits dst src
    (old.coordinate .minimum 2 old.currentObservation).map fun next =>
      { lanes := onDomain s.lanes dst fun oldLane =>
          { oldLane with landing := withHead oldLane.landing src next.head }
        credits := updateCredit s.credits dst src next }
  | .transport dst snapshot =>
    some { s with lanes := onDomain s.lanes dst fun old =>
      { old with landing := transportView s.credits dst snapshot } }
  | .stutter => some s

/-- Only RDMA delivery is external. The transport supplies destination-visible
cell identity on the committed window and a nondecreasing published tail.
The executable transition obtains head from the shared eight-reader scan. -/
def DeliveryEdge (s : State) : Action → Prop
  | .transport dst snapshot => ∀ reader src,
    let view := (transportView s.credits dst snapshot).link src
    (s.lanes dst reader |>.landing.link src).published ≤ view.published ∧
    view.Live (Fixture.config dst reader) src
  | _ => True

def Transition (s t : State) : Prop :=
  ∃ action, s.step action = some t ∧ s.DeliveryEdge action

def done (s : State) (dst src : Fin 2) (reader : Fin 8) : Nat :=
  (s.lanes dst reader).forwarder.selection.cursors.get src

def count (dst src : Fin 2) : Nat := (Fixture.routedRecords src dst).length

theorem stream_count (dst src : Fin 2) (reader : Fin 8) :
    ((Fixture.config dst reader).stream src).length = count dst src := by
  rcases source_cases src with rfl | rfl <;> simp [count, Fixture.config, Inputs.stream]

structure Sound (s : State) : Prop where
  lanes : ∀ dst reader, (s.lanes dst reader).Sound (Fixture.config dst reader)
  scan : ∀ dst src, (s.credits dst src).Sound (count dst src) (s.done dst src)
  heads : ∀ dst src reader, (s.lanes dst reader |>.landing.link src).head = (s.credits dst src).head
  reports : ∀ dst src reader, (s.credits dst src).reported reader =
    (s.lanes dst reader).forwarder.reported.get src
  retirement : ∀ dst src reader, (s.credits dst src).retired reader =
    (s.lanes dst reader).forwarder.retired

theorem initial_sound : initial.Sound := by
  refine ⟨fun d r => Lane.initial_sound _, ?_, ?_, ?_, ?_⟩
  · intro dst src
    have allZero : initial.done dst src = fun _ => 0 := by
      funext r
      simp [done, initial, JointState.initial, Lane.initial, Forwarder.initial, Lanes.get]
    rw [allZero]
    exact Credit.sound_initial _
  · intro dst src reader
    simp [initial, JointState.initial, Lane.initial, Landing.initial, Landing.link]
  · intro dst src reader
    rcases source_cases src with rfl | rfl <;>
      rfl
  · intros; rfl

theorem reflectReader_sound {c : Credit 8} {n : Nat} {complete : Fin 8 → Nat}
    (hs : c.Sound n complete) {r : Fin 8} {f : Forwarder} {src : Fin 2}
    (reported : f.reported.get src ≤ complete r)
    (ended : f.retired = true → complete r = n)
    (mono : c.retired r = true → f.retired = true) :
    (reflectReader c r f src).Sound n complete := by
  refine { hs with reportBound := ?_, retiredAtEnd := ?_, emptyScan := ?_ }
  · intro other
    by_cases same : other = r
    · subst other
      simpa [reflectReader] using reported
    · simpa [reflectReader, bind_other _ _ _ _ same] using hs.reportBound other
  · intro other finished
    by_cases same : other = r
    · subst other
      exact ended (by simpa [reflectReader] using finished)
    · exact hs.retiredAtEnd other (by simpa [reflectReader, bind_other _ _ _ _ same] using finished)
  · intro empty other visited
    have wasRetired := hs.emptyScan empty other visited
    by_cases same : other = r
    · subst other
      simpa [reflectReader] using mono wasRetired
    · simpa [reflectReader, bind_other _ _ _ _ same] using wasRetired

/-- The forwarder has one retirement write. Every other forwarder action
retains the flag. -/
theorem retired_monotone {f next : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    {action : ForwardOp} (edge : f.step cfg landing head false action = some next) :
    f.retired = true → next.retired = true := by
  intro retired
  cases action
  case poll => simp [Forwarder.step, retired] at edge
  case metadata =>
    simp only [Forwarder.step] at edge
    cases h : f.selection.step cfg landing .skip <;> simp [h] at edge
    subst next
    exact retired
  case pullIssue =>
    cases h : f.selection.step cfg landing .issue <;>
      cases p : f.pipe.step (f.procIssue landing) <;>
      simp [Forwarder.step, h, p] at edge
    subst next
    exact retired
  case pullObserve =>
    cases h : f.selection.step cfg landing .observe <;>
      cases p : f.pipe.step .pullObserve <;>
      simp [Forwarder.step, h, p] at edge
    subst next
    exact retired
  case report => simp [Forwarder.step, retired] at edge
  case retire => simp [Forwarder.step, retired] at edge
  case pipe op =>
    by_cases allowed : f.permit op = true
    · cases h : f.pipe.step (f.op cfg landing head false op) <;>
        simp [Forwarder.step, Forwarder.forwardPipe, allowed, h] at edge
      subst next
      exact retired
    · simp [Forwarder.step, Forwarder.forwardPipe, allowed] at edge

private theorem forward_sound {s : State} (hs : s.Sound) {dst : Fin 2} {reader : Fin 8}
    {op : ForwardOp} {next : Forwarder}
    (edge : (s.lanes dst reader).forwarder.step (Fixture.config dst reader) (s.lanes dst reader).landing
      (s.lanes dst reader).receiver.head false op = some next) :
    ({ lanes := setLane s.lanes dst reader { s.lanes dst reader with forwarder := next }
       credits := fun d src => if d = dst then reflectReader (s.credits d src) reader next src
                                 else s.credits d src } : State).Sound := by
  let old := s.lanes dst reader
  let nextLane := { old with forwarder := next }
  let after : State := ⟨setLane s.lanes dst reader nextLane,
    fun d src => if d = dst then reflectReader (s.credits d src) reader next src else s.credits d src⟩
  change after.Sound
  have lane := hs.lanes dst reader
  obtain ⟨forward, advances⟩ := Forwarder.step_sound lane.forwarder
    (Fixture.well_formed dst reader) lane.provider edge
  have nextSound : nextLane.Sound (Fixture.config dst reader) :=
    ⟨⟨lane.provider.live, fun src => Nat.le_trans (lane.provider.head src) (advances.cursor src)⟩,
      forward, Receiver.refresh lane.receiver advances.pub advances.records⟩
  have advancesDone (d src : Fin 2) (r : Fin 8) : s.done d src r ≤ after.done d src r := by
    by_cases changed : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := changed
      simpa [done, after, setLane, nextLane] using advances.cursor src
    · simp [done, after, setLane, changed]
  have boundDone (d src : Fin 2) (r : Fin 8) : after.done d src r ≤ count d src := by
    by_cases changed : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := changed
      have bound := forward.selector.inRange src
      have eq := stream_count d src r
      simp [Selector.scanned] at bound
      simp [done, after, setLane, nextLane]
      omega
    · simpa [done, after, setLane, changed] using (hs.scan d src).doneBound r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d r
    by_cases changed : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := changed
      simpa [after, setLane] using nextSound
    · simpa [after, setLane, changed] using hs.lanes d r
  · intro d src
    have prior := (hs.scan d src).advance (advancesDone d src) (boundDone d src)
    by_cases same : d = dst
    · subst d
      simp only [after, ite_true, eq_self]
      apply reflectReader_sound prior
      · simpa [done, after, setLane, nextLane] using (forward.reportsValid src).1
      · intro ended
        have eq := forward.retiredDone ended src
        simpa [done, after, setLane, nextLane, stream_count] using eq
      · intro ended
        exact retired_monotone edge ((hs.retirement dst src reader) ▸ ended)
    · simpa [after, same] using prior
  · intro d src r
    by_cases changed : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := changed
      simpa [after, setLane, nextLane, reflectReader] using hs.heads d src r
    · simpa [after, setLane, changed, reflectReader, apply_ite Credit.head] using hs.heads d src r
  · intro d src r
    by_cases same : d = dst
    · subst d
      by_cases picked : r = reader
      · subst r
        simp [after, setLane, nextLane, reflectReader]
      · simpa [after, setLane, picked, reflectReader, bind_other _ _ _ _ picked] using hs.reports dst src r
    · simpa [after, setLane, same] using hs.reports d src r
  · intro d src r
    by_cases same : d = dst
    · subst d
      by_cases picked : r = reader
      · subst r
        simp [after, setLane, nextLane, reflectReader]
      · simpa [after, setLane, picked, reflectReader, bind_other _ _ _ _ picked] using hs.retirement dst src r
    · simpa [after, setLane, same] using hs.retirement d src r

private theorem receive_sound {s : State} (hs : s.Sound) {dst : Fin 2} {reader : Fin 8}
    {op : ReceiveOp} {next : Receiver}
    (edge : (s.lanes dst reader).receiver.step (Fixture.config dst reader)
      (s.lanes dst reader).forwarder.peer .good op = some next) :
    ({ s with lanes := setLane s.lanes dst reader { s.lanes dst reader with receiver := next } } : State).Sound := by
  let nextLane := { s.lanes dst reader with receiver := next }
  let after := { s with lanes := setLane s.lanes dst reader nextLane }
  change after.Sound
  have localStep : (s.lanes dst reader).step (Fixture.config dst reader) {} (.receive op) = some nextLane := by
    simp [Lane.step, edge, nextLane]
  have lane := Lane.step_sound (op := .receive op) (Fixture.well_formed dst reader)
    (hs.lanes dst reader) trivial localStep
  have doneEqual : after.done = s.done := by
    funext d src r
    by_cases same : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := same
      simp [after, done, setLane, nextLane]
    · simp [after, done, setLane, same]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d r
    by_cases same : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := same
      simpa [after, setLane] using lane
    · simpa [after, setLane, same] using hs.lanes d r
  · intro d src
    rw [doneEqual]
    exact hs.scan d src
  all_goals
    intro d src r
    by_cases same : d = dst ∧ r = reader
    · obtain ⟨rfl,rfl⟩ := same
      first
      | simpa [after, setLane, nextLane] using hs.heads d src r
      | simpa [after, setLane, nextLane] using hs.reports d src r
      | simpa [after, setLane, nextLane] using hs.retirement d src r
    · first
      | simpa [after, setLane, same] using hs.heads d src r
      | simpa [after, setLane, same] using hs.reports d src r
      | simpa [after, setLane, same] using hs.retirement d src r

private theorem coordinate_fields {c next : Credit 8} {observed : Observation}
    (edge : c.coordinate .minimum 2 observed = some next) :
    next.reported = c.reported ∧ next.retired = c.retired := by
  cases observed <;> simp only [Credit.coordinate] at edge
  all_goals
    repeat' split at edge
    all_goals try contradiction
    all_goals cases edge
    all_goals exact ⟨rfl,rfl⟩

private theorem coordinate_sound {s : State} (hs : s.Sound) {dst src : Fin 2} {next : Credit 8}
    (edge : (s.credits dst src).coordinate .minimum 2 (s.credits dst src).currentObservation = some next) :
    ({ lanes := onDomain s.lanes dst fun old =>
          { old with landing := withHead old.landing src next.head }
       credits := updateCredit s.credits dst src next } : State).Sound := by
  let after : State := ⟨onDomain s.lanes dst fun old =>
    { old with landing := withHead old.landing src next.head }, updateCredit s.credits dst src next⟩
  change after.Sound
  obtain ⟨strong, headGrows⟩ := (hs.scan dst src).coordinate (by decide : 0 < 2) edge
  have doneEqual : after.done = s.done := by
    funext d which r
    by_cases same : d = dst <;> simp [after, done, onDomain, same]
  have tally (d which : Fin 2) : (after.credits d which).Sound (count d which) (s.done d which) := by
    by_cases here : d = dst ∧ which = src
    · obtain ⟨rfl,rfl⟩ := here
      simpa [after, updateCredit] using strong
    · simpa [after, updateCredit, here] using hs.scan d which
  have linkHead : ∀ d which r, (after.lanes d r |>.landing.link which).head = (after.credits d which).head := by
    intro d which r
    by_cases same : d = dst
    · subst d
      by_cases selected : which = src
      · subst which
        simp [after, onDomain, updateCredit]
      · simpa [after, onDomain, updateCredit, selected] using hs.heads dst which r
    · simpa [after, onDomain, updateCredit, same] using hs.heads d which r
  refine ⟨?_, ?_, linkHead, ?_, ?_⟩
  · intro d r
    by_cases same : d = dst
    · subst d
      let old := s.lanes dst r
      let view := withHead old.landing src next.head
      have active := hs.lanes dst r
      have grows : ∀ which, (old.landing.link which).head ≤ (view.link which).head := by
        intro which
        by_cases selected : which = src
        · subst which
          have previous := hs.heads dst src r
          simpa [view, old, previous] using headGrows
        · simp [view, selected]
      have provider : old.forwarder.selection.Provider (Fixture.config dst r) view := by
        constructor
        · intro which
          obtain ⟨bound, content⟩ := active.provider.live which
          refine ⟨?_, ?_⟩
          · simpa [view] using bound
          · intro q lo hi
            have atOld := content q (Nat.le_trans (grows which) lo) (by simpa [view] using hi)
            simpa [view, LinkView.value] using atOld
        · intro which
          have bounded := (tally dst which).headBound r
          have actual : (view.link which).head = (after.credits dst which).head := by
            simpa [after, onDomain, view, old] using linkHead dst which r
          change (view.link which).head ≤ s.done dst which r
          exact actual ▸ bounded
      have fwd := Forwarder.landing_refresh active.forwarder (new := view) (fun which => by simp [view, old])
      simpa [after, onDomain, view, old] using
        (show ({ old with landing := view } : Lane).Sound (Fixture.config dst r) from
          ⟨provider, fwd, active.receiver⟩)
    · simpa [after, onDomain, same] using hs.lanes d r
  · intro d which
    rw [doneEqual]
    exact tally d which
  · intro d which r
    have field := (coordinate_fields edge).1
    by_cases same : d = dst
    · subst d
      by_cases selected : which = src
      · subst which
        simpa [after, updateCredit, onDomain, field] using hs.reports dst src r
      · simpa [after, updateCredit, onDomain, selected] using hs.reports dst which r
    · simpa [after, updateCredit, onDomain, same] using hs.reports d which r
  · intro d which r
    have field := (coordinate_fields edge).2
    by_cases same : d = dst
    · subst d
      by_cases selected : which = src
      · subst which
        simpa [after, updateCredit, onDomain, field] using hs.retirement dst src r
      · simpa [after, updateCredit, onDomain, selected] using hs.retirement dst which r
    · simpa [after, updateCredit, onDomain, same] using hs.retirement d which r

private theorem transport_sound {s : State} (hs : s.Sound) {dst : Fin 2} {snapshot : Landing}
    (given : s.DeliveryEdge (.transport dst snapshot)) :
    ({ s with lanes := onDomain s.lanes dst fun old =>
      { old with landing := transportView s.credits dst snapshot } } : State).Sound := by
  let view := transportView s.credits dst snapshot
  let after := { s with lanes := onDomain s.lanes dst fun old => { old with landing := view } }
  change after.Sound
  have doneEqual : after.done = s.done := by
    funext d which r
    by_cases same : d = dst <;> simp [after, done, onDomain, same]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d r
    by_cases same : d = dst
    · subst d
      let old := s.lanes dst r
      have input : old.InputEdge (Fixture.config dst r) (.landing view) := by
        exact ⟨⟨fun src => (given r src).2, fun src => by
          have bound := (hs.scan dst src).headBound r
          simpa [view, done] using bound⟩, fun src => (given r src).1⟩
      have sound := Lane.step_sound (Fixture.well_formed dst r) (hs.lanes dst r) input rfl
      simpa [after, onDomain] using sound
    · simpa [after, onDomain, same] using hs.lanes d r
  · intro dst src
    rw [doneEqual]
    exact hs.scan dst src
  · intro d src r
    by_cases same : d = dst
    · subst d
      simp [after, onDomain, view]
    · simpa [after, onDomain, same] using hs.heads d src r
  all_goals
    intro d src r
    by_cases same : d = dst
    · subst d
      first
      | simpa [after, onDomain] using hs.reports dst src r
      | simpa [after, onDomain] using hs.retirement dst src r
    · first
      | simpa [after, onDomain, same] using hs.reports d src r
      | simpa [after, onDomain, same] using hs.retirement d src r

theorem step_sound {s t : State} (hs : s.Sound) {action : Action}
    (delivery : s.DeliveryEdge action) (edge : s.step action = some t) : t.Sound := by
  cases action with
  | forward dst reader op =>
    simp only [step, Lane.step] at edge
    cases hf : (s.lanes dst reader).forwarder.step (Fixture.config dst reader) (s.lanes dst reader).landing
        (s.lanes dst reader).receiver.head false op with
    | none => simp [hf] at edge
    | some next =>
      simp [hf] at edge
      subst t
      exact forward_sound hs hf
  | receive dst reader op =>
    simp only [step, Lane.step] at edge
    cases hr : (s.lanes dst reader).receiver.step (Fixture.config dst reader)
        (s.lanes dst reader).forwarder.peer .good op with
    | none => simp [hr] at edge
    | some next =>
      simp [hr] at edge
      subst t
      exact receive_sound hs hr
  | coordinate dst src =>
    simp only [step] at edge
    cases hc : (s.credits dst src).coordinate .minimum 2 (s.credits dst src).currentObservation with
    | none => simp [hc] at edge
    | some next =>
      simp [hc] at edge
      subst t
      exact coordinate_sound hs hc
  | transport dst snapshot =>
    cases edge
    exact transport_sound hs delivery
  | stutter =>
    cases edge
    exact hs

theorem reachable_sound {s : State} (reached : CommVerify.Reachable Transition initial s) : s.Sound := by
  apply reached.invariant initial_sound
  rintro _ _ ⟨action, edge, requested⟩ hs
  exact step_sound hs requested edge

theorem all_reader_credit {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst src reader, (s.credits dst src).head ≤ s.done dst src reader :=
  fun dst src reader => ((reachable_sound reached).scan dst src).headBound reader

theorem all_receiver_placements {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst reader,
      (∀ entry ∈ (s.lanes dst reader).receiver.book.entries,
        (orderedOutput (Fixture.config dst reader).wanted)[entry.2]? = some entry.1) ∧
      ((s.lanes dst reader).receiver.book.entries.map Prod.snd).Nodup ∧
      (∀ (row : Nat) (img : Image), (s.lanes dst reader).receiver.output[row]? = some (some img) →
        (orderedOutput (Fixture.config dst reader).wanted)[row]? = some img) := by
  intro dst reader
  have good := ((reachable_sound reached).lanes dst reader).receiver
  exact ⟨good.placement.placed, good.placement.unique, good.outputOnly⟩

theorem all_ready_outputs {s : State} (reached : CommVerify.Reachable Transition initial s) :
    ∀ dst reader, (s.lanes dst reader).receiver.ready = true →
      (s.lanes dst reader).receiver.output = (orderedOutput (Fixture.config dst reader).wanted).map some ∧
      ((s.lanes dst reader).receiver.book.entries.map Prod.snd).Nodup :=
  fun dst reader ready => Receiver.completed_output ((reachable_sound reached).lanes dst reader).receiver ready

#assert_proof_axioms all_reader_credit
#assert_proof_axioms all_receiver_placements
#assert_proof_axioms all_ready_outputs

end State
end JointReceiver.JointCredit
