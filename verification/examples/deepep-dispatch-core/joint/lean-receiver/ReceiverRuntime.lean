import ForwardSelection

namespace JointReceiver

/-- View of the NVL queue that a receiver can observe. The forwarder is the
single writer of the cells and tail; the receiver owns the returned head. -/
structure Peer where
  reserved : Nat := 0
  written : Nat := 0
  published : Nat := 0
  cells : List (Option Image) := []
  deriving Repr, DecidableEq

namespace Peer
def value (p : Peer) (capacity q : Nat) : Option Image :=
  p.cells[q % capacity]?.getD none

def Live (p : Peer) (capacity head : Nat) (records : List Image) : Prop :=
  head ≤ p.published ∧ p.published ≤ p.written ∧ p.written ≤ p.reserved ∧
  p.reserved ≤ head + capacity ∧ p.reserved ≤ records.length ∧
  p.cells.length = capacity ∧
  ∀ q, head ≤ q → q < p.written → p.value capacity q = records[q]?

theorem live_published {p : Peer} {capacity head : Nat} {records : List Image}
    (live : p.Live capacity head records) {q : Nat} (lo : head ≤ q) (hi : q < p.published) :
    p.value capacity q = records[q]? ∧ q < records.length := by
  obtain ⟨_, a, b, _, d, _, cell⟩ := live
  exact ⟨cell q lo (by omega), by omega⟩
end Peer

structure Receiver where
  pipe : Pipe Image := {}
  book : Book := {}
  lastReads : List (Option Image) := []
  head : Nat := 0
  exited : Bool := false
  ready : Bool := false
  output : List (Option Image) := []
  deriving Repr, DecidableEq

inductive ReceivePipeOp where
  | pullIssue | pullRead | pullComplete | pullObserve | storeIssue | storeRead | storeWrite | readObserve
  deriving Repr, DecidableEq

inductive ReceiveOp where
  | metadata | lastRead | credit | exit | ready
  | pipe (op : ReceivePipeOp)
  deriving Repr, DecidableEq

namespace Receiver
def initial (cfg : Inputs) : Receiver :=
  { output := List.replicate cfg.total none }

def op (r : Receiver) (cfg : Inputs) (peer : Peer) : ReceivePipeOp → PipeOp Image
  | .pullIssue => .pullIssue (decide (r.pipe.pullIssued < r.book.entries.length ∧
      r.pipe.pullIssued ≤ r.lastReads.length ∧ r.pipe.pullIssued < peer.published))
  | .pullRead => .pullRead (peer.value cfg.peerCapacity r.pipe.pullData.length)
  | .pullComplete => .pullComplete
  | .pullObserve => .pullObserve
  | .storeIssue => .storeIssue false (decide (r.pipe.storeIssued < max 1 cfg.total))
  | .storeRead => .storeRead
  | .storeWrite => .storeWrite
  | .readObserve => .readObserve

def install (r : Receiver) (cfg : Inputs) : List (Option Image) :=
  match r.book.entries[r.pipe.storeWritten]? with
  | none => r.output
  | some entry =>
    if entry.2 < cfg.total then
      r.output.set entry.2 (r.pipe.storeData[r.pipe.storeWritten]?.getD none)
    else r.output

def receivePipe (r : Receiver) (cfg : Inputs) (peer : Peer) (action : ReceivePipeOp) : Option Receiver :=
  (r.pipe.step (r.op cfg peer action)).map fun next =>
    { r with
      pipe := next
      output := if action = .storeWrite then r.install cfg else r.output }

def creditCandidate (r : Receiver) : Nat :=
  min (min r.pipe.pullObserved r.pipe.readObserved) r.lastReads.length

def step (r : Receiver) (cfg : Inputs) (peer : Peer) (mode : PlaceMode) : ReceiveOp → Option Receiver
  | .metadata =>
    let q := r.book.entries.length
    if q = r.pipe.pullIssued ∧ q = r.pipe.pullObserved ∧ q < peer.published then
      (peer.value cfg.peerCapacity q).map fun img => { r with book := r.book.note cfg.wanted mode img }
    else none
  | .lastRead =>
    let q := r.lastReads.length
    if q < r.pipe.storeIssued then
      some { r with lastReads := r.lastReads ++ [peer.value cfg.peerCapacity q] }
    else none
  | .credit =>
    if r.head < r.creditCandidate then some { r with head := r.creditCandidate } else none
  | .exit =>
    if r.exited = false ∧ r.head = cfg.total then some { r with exited := true } else none
  | .ready =>
    if r.exited ∧ r.ready = false ∧ r.pipe.storeWritten = cfg.total then some { r with ready := true } else none
  | .pipe action => r.receivePipe cfg peer action

/-- Constraints needed at actual peer reads. None of these are step guards
derived from the desired placement property. -/
structure Counters (r : Receiver) (published : Nat) : Prop where
  shape : r.pipe.Shape
  issueAfterMeta : r.pipe.pullIssued ≤ r.book.entries.length
  metaLimit : r.book.entries.length ≤ r.pipe.pullObserved + 1
  metaPublished : r.book.entries.length ≤ published
  lastAfterIssue : r.lastReads.length ≤ r.pipe.storeIssued
  headLimit : r.head ≤ r.creditCandidate

structure Sound (r : Receiver) (cfg : Inputs) (published : Nat) (records : List Image) : Prop where
  counters : r.Counters published
  metadata : r.book.images <+: records
  placement : r.book.Sound cfg.wanted
  payload : r.pipe.Data fun q => records[q]?
  lastRead : ∀ q, q < r.lastReads.length → r.lastReads[q]? = some (records[q]?)
  outputLength : r.output.length = cfg.total
  outputOnly : ∀ (pos : Nat) (img : Image), r.output[pos]? = some (some img) → (orderedOutput cfg.wanted)[pos]? = some img
  outputWritten : ∀ q e, q < r.pipe.storeWritten → r.book.entries[q]? = some e →
    r.output[e.2]? = some (some e.1)
  exitedHead : r.exited = true → r.head = cfg.total
  readyCount : r.ready = true → r.pipe.storeWritten = cfg.total

theorem initial_sound (cfg : Inputs) :
    (initial cfg).Sound cfg 0 [] := by
  refine ⟨⟨Pipe.initial_shape, ?_, ?_, ?_, ?_, ?_⟩, ?_, Book.initial_sound _, Pipe.initial_data _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [initial, Book.images, creditCandidate, List.getElem?_replicate]

theorem refresh {r : Receiver} {cfg : Inputs} {oldPub newPub : Nat} {oldRecords newRecords : List Image}
    (h : r.Sound cfg oldPub oldRecords) (pub : oldPub ≤ newPub) (pref : oldRecords <+: newRecords) :
    r.Sound cfg newPub newRecords := by
  have len : r.book.entries.length ≤ oldRecords.length := by
    simpa [Book.images] using h.metadata.length_le
  have shape := h.counters.shape
  rcases shape with ⟨a,b,c,d,e,f,g,k,l,m,n,u⟩
  refine { h with
    counters := { h.counters with metaPublished := Nat.le_trans h.counters.metaPublished pub }
    metadata := h.metadata.trans pref
    payload := Pipe.data_extend h.counters.shape h.payload fun q inside =>
      prefix_lookup pref (by have lower := h.counters.issueAfterMeta; omega)
    lastRead := ?_ }
  intro q inside
  rw [h.lastRead q inside, prefix_lookup pref (by
    have last := h.counters.lastAfterIssue
    have lower := h.counters.issueAfterMeta
    omega)]

private theorem heads {r : Receiver} {p : Nat} (h : r.Counters p) :
    r.head ≤ r.pipe.pullObserved ∧ r.head ≤ r.pipe.readObserved ∧ r.head ≤ r.lastReads.length := by
  simpa [creditCandidate, Nat.le_min] using h.headLimit

/-- The metadata action uses the acquired peer tail. Its operand is the
actual cell, protected against both premature publication and reuse. -/
theorem metadata_from_peer {r : Receiver} {cfg : Inputs} {peer : Peer} {records : List Image}
    (h : r.Counters peer.published) (live : peer.Live cfg.peerCapacity r.head records)
    (observed : r.book.entries.length = r.pipe.pullIssued ∧
      r.book.entries.length = r.pipe.pullObserved ∧ r.book.entries.length < peer.published) :
    peer.value cfg.peerCapacity r.book.entries.length = records[r.book.entries.length]? :=
  (Peer.live_published live (by have prior := (heads h).1; omega) observed.2.2).1

private theorem extend_prefix {xs ys : List α} {x : α} {q : Nat}
    (pre : xs <+: ys) (len : q = xs.length) (atNext : ys[q]? = some x) : xs ++ [x] <+: ys := by
  subst q
  rw [List.prefix_iff_eq_take] at pre ⊢
  rw [List.length_append, List.length_singleton, List.take_add_one, atNext]
  simp [← pre]

private theorem record_entry {r : Receiver} {cfg : Inputs} {pub : Nat} {records : List Image}
    (hs : r.Sound cfg pub records) {q : Nat} {e : Image × Nat}
    (entry : r.book.entries[q]? = some e) : records[q]? = some e.1 := by
  have inside := (List.getElem?_eq_some_iff.mp entry).1
  have hq : q < r.book.images.length := by simpa [Book.images] using inside
  rw [← prefix_lookup hs.metadata hq]
  simp [Book.images, List.getElem?_map, entry]

private theorem output_write {r : Receiver} {cfg : Inputs} {pub : Nat} {records : List Image}
    (hs : r.Sound cfg pub records) (writes : r.pipe.storeWritten < r.pipe.storeData.length) :
    (r.install cfg).length = cfg.total ∧
    (∀ (pos : Nat) (img : Image), (r.install cfg)[pos]? = some (some img) → (orderedOutput cfg.wanted)[pos]? = some img) ∧
    (∀ q e, q < r.pipe.storeWritten + 1 → r.book.entries[q]? = some e →
       (r.install cfg)[e.2]? = some (some e.1)) := by
  let now := r.pipe.storeWritten
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩ := hs.counters.shape
  have low := hs.counters.issueAfterMeta
  have inBook : now < r.book.entries.length := by omega
  let new := r.book.entries[now]
  have atNow : r.book.entries[now]? = some new := List.getElem?_eq_getElem inBook
  have atData : r.pipe.storeData[now]? = some (some new.1) := by
    rw [hs.payload.2.1 now writes]
    exact congrArg some (record_entry hs atNow)
  have cell := hs.placement.placed new (List.mem_iff_getElem?.mpr ⟨now, atNow⟩)
  have inRows : new.2 < cfg.total := (List.getElem?_eq_some_iff.mp cell).1
  have inOutput : new.2 < r.output.length := by rwa [hs.outputLength]
  have effect : r.install cfg = r.output.set new.2 (some new.1) := by
    have eqNow : r.pipe.storeWritten = now := rfl
    rw [install, eqNow, atNow, atData]
    simp [inRows]
  rw [effect]
  refine ⟨by rw [List.length_set, hs.outputLength], ?_, ?_⟩
  · intro pos img seen
    by_cases same : pos = new.2
    · subst pos
      rw [List.getElem?_set_self inOutput] at seen
      simp at seen
      simpa [seen] using cell
    · rw [List.getElem?_set_ne (Ne.symm same)] at seen
      exact hs.outputOnly pos img seen
  · intro q item done entry
    by_cases current : q = now
    · subst q
      have same : item = new := Option.some.inj (entry.symm.trans atNow)
      simpa [same] using List.getElem?_set_self (a := some new.1) inOutput
    · have qInside := (List.getElem?_eq_some_iff.mp entry).1
      have distinct : new.2 ≠ item.2 := by
        intro equal
        apply current
        apply List.Nodup.eq_of_getElem?_eq hs.placement.unique (by simpa using qInside)
        simp [List.getElem?_map, entry, atNow, equal]
      rw [List.getElem?_set_ne distinct]
      exact hs.outputWritten q item (by omega) entry

private theorem pipe_input {r : Receiver} {cfg : Inputs} {peer : Peer} {records : List Image}
    {action : ReceivePipeOp} {next : Pipe Image} (h : r.Counters peer.published)
    (live : peer.Live cfg.peerCapacity r.head records)
    (edge : r.pipe.step (r.op cfg peer action) = some next) :
    r.pipe.ReadInput (fun q => records[q]?) (r.op cfg peer action) := by
  cases action <;> try trivial
  simp only [op, Pipe.step] at edge
  split at edge
  next enabled =>
    have hi : r.pipe.pullData.length < peer.published := by
      have a := h.issueAfterMeta
      have b := h.metaPublished
      omega
    have lo : r.head ≤ r.pipe.pullData.length := by
      have head := (heads h).1
      rcases h.shape with ⟨a,b,c,d,e,f,g,k,l,m,n,u⟩
      omega
    exact (Peer.live_published live lo hi).1
  next _ => simp at edge

private theorem pipe_sound {r : Receiver} {cfg : Inputs} {peer : Peer} {records : List Image}
    {action : ReceivePipeOp} {next : Pipe Image} (hs : r.Sound cfg peer.published records)
    (live : peer.Live cfg.peerCapacity r.head records)
    (edge : r.pipe.step (r.op cfg peer action) = some next) :
    ({ r with pipe := next, output := if action = .storeWrite then r.install cfg else r.output } :
      Receiver).Sound cfg peer.published records := by
  have shape := Pipe.shape_step hs.counters.shape edge (by cases action <;> simp [op])
  have data := Pipe.data_step hs.counters.shape hs.payload (pipe_input hs.counters live edge) edge
  obtain ⟨_, prevMeta, metaLimit, metaPub, lastIssue, headBound⟩ := hs.counters
  obtain ⟨headPull, headRead, headLast⟩ := heads hs.counters
  have fields := hs.counters.shape
  rcases fields with ⟨ss1,ss2,ss3,ss4,ss5,ss6,ss7,ss8,ss9,ss10,ss11,ss12⟩
  have totalBound : r.book.entries.length ≤ cfg.total := hs.placement.length_bound
  have safety : next.pullIssued ≤ r.book.entries.length ∧
      r.book.entries.length ≤ next.pullObserved + 1 ∧ r.lastReads.length ≤ next.storeIssued ∧
      r.head ≤ min (min next.pullObserved next.readObserved) r.lastReads.length ∧
      (r.ready = true → next.storeWritten = cfg.total) := by
    have oldReady := hs.readyCount
    cases action <;> simp only [op, Pipe.step] at edge
    all_goals
      split at edge
      next guard =>
        cases edge
        simp only [Nat.le_min]
        try simp only [decide_eq_true_eq] at guard
        repeat' apply And.intro
        all_goals first
          | omega
          | (intro ready; have old := oldReady ready; omega)
      next _ => simp at edge
  obtain ⟨nextMeta, nextLimit, nextLast, nextHead, readySafe⟩ := safety
  refine ⟨⟨shape, nextMeta, nextLimit, metaPub, nextLast, nextHead⟩, hs.metadata,
    hs.placement, data, hs.lastRead, ?_, ?_, ?_, hs.exitedHead, readySafe⟩
  · by_cases write : action = .storeWrite
    · subst action
      simp only [op, Pipe.step] at edge
      split at edge
      next active => simpa using (output_write hs active).1
      next _ => simp at edge
    · simpa [write] using hs.outputLength
  · by_cases write : action = .storeWrite
    · subst action
      simp only [op, Pipe.step] at edge
      split at edge
      next active => simpa using (output_write hs active).2.1
      next _ => simp at edge
    · simpa [write] using hs.outputOnly
  · cases action
    all_goals
      simp only [op, Pipe.step] at edge
      split at edge
      next active =>
        cases edge
        first | simpa using (output_write hs active).2.2 | simpa using hs.outputWritten
      next _ => simp at edge

theorem step_sound {r t : Receiver} {cfg : Inputs} {peer : Peer} {records : List Image}
    {action : ReceiveOp} (hs : r.Sound cfg peer.published records)
    (live : peer.Live cfg.peerCapacity r.head records) (prefixes : SourcesPrefix records cfg.wanted)
    (edge : r.step cfg peer .good action = some t) :
    t.Sound cfg peer.published records := by
  cases action with
  | metadata =>
    simp only [step] at edge
    split at edge
    next observed =>
      have identity := metadata_from_peer hs.counters live observed
      rw [identity] at edge
      cases actual : records[r.book.entries.length]? with
      | none => simp [actual] at edge
      | some img =>
        rw [actual] at edge
        have eq : { r with book := r.book.note cfg.wanted .good img } = t := Option.some.inj edge
        subst t
        have length := (List.getElem?_eq_some_iff.mp actual).1
        have extended := extend_prefix hs.metadata (q := r.book.entries.length) (by simp [Book.images]) actual
        have healthyBook := Book.note_sound hs.placement (sourcesPrefix_pre extended prefixes)
        have ⟨shape, issueMeta, metaLimit, _, lastIssue, headLim⟩ := hs.counters
        refine ⟨⟨shape, ?_, ?_, ?_, lastIssue, headLim⟩, ?_, healthyBook, hs.payload, hs.lastRead,
          hs.outputLength, hs.outputOnly, ?_, hs.exitedHead, hs.readyCount⟩
        · simp [Book.note_entries]; omega
        · simp [Book.note_entries]; omega
        · simp [Book.note_entries]; omega
        · simpa [Book.note_images] using extended
        · intro q e written entry
          change q < r.pipe.storeWritten at written
          rw [Book.note_entries] at entry
          have old : q < r.book.entries.length := by
            obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := shape
            omega
          rw [List.getElem?_append_left old] at entry
          exact hs.outputWritten q e written entry
    next _ => simp at edge
  | lastRead =>
    simp only [step] at edge
    split at edge
    next enabled =>
      cases edge
      have hq := hs.counters
      have seen := Peer.live_published live (heads hq).2.2 (by
        obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := hq.shape
        have afterMeta := hq.issueAfterMeta
        have beforePub := hq.metaPublished
        omega)
      refine { hs with
        counters := { hq with lastAfterIssue := ?_, headLimit := ?_ }
        lastRead := ?_ }
      · simp; omega
      · simp [creditCandidate, Nat.le_min]
        obtain ⟨x,y,z⟩ := heads hq
        omega
      · intro q inside
        by_cases old : q < r.lastReads.length
        · rw [List.getElem?_append_left old]; exact hs.lastRead q old
        · have same : q = r.lastReads.length := by simp at inside; omega
          subst q
          simpa using seen.1
    next _ => simp at edge
  | credit =>
    simp only [step] at edge
    split at edge
    next enabled =>
      cases edge
      refine { hs with counters := { hs.counters with headLimit := Nat.le_refl _ }, exitedHead := ?_ }
      intro exited
      have prior := hs.exitedHead exited
      have limit := hs.counters
      have cap : r.book.entries.length ≤ cfg.total := hs.placement.length_bound
      have issue := limit.issueAfterMeta
      have shp := limit.shape
      have cand : r.creditCandidate ≤ r.pipe.pullObserved :=
        Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := shp
      omega
    next _ => simp at edge
  | exit =>
    simp only [step] at edge
    split at edge
    next guard =>
      cases edge
      obtain ⟨a,b,c,d,e,f⟩ := hs.counters
      exact { hs with counters := ⟨a,b,c,d,e,f⟩, exitedHead := fun _ => guard.2 }
    next _ => simp at edge
  | ready =>
    simp only [step] at edge
    split at edge
    next guard =>
      cases edge
      obtain ⟨a,b,c,d,e,f⟩ := hs.counters
      exact { hs with counters := ⟨a,b,c,d,e,f⟩, readyCount := fun _ => guard.2.2 }
    next _ => simp at edge
  | pipe action =>
    simp only [step, receivePipe] at edge
    cases hp : r.pipe.step (r.op cfg peer action) with
    | none => simp [hp] at edge
    | some next =>
      simp only [hp, Option.map_some, Option.some.injEq] at edge
      subst t
      exact pipe_sound hs live hp

theorem head_published {r : Receiver} {published : Nat} (hs : r.Counters published) :
    r.head ≤ published := by
  have read := (heads hs).1
  have issued := hs.issueAfterMeta
  have pub := hs.metaPublished
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := hs.shape
  omega

theorem head_monotone {r next : Receiver} {cfg : Inputs} {wire : Peer} {mode : PlaceMode}
    {action : ReceiveOp} (edge : r.step cfg wire mode action = some next) : r.head ≤ next.head := by
  cases action
  all_goals simp only [step, receivePipe] at edge
  case pipe op =>
    cases pp : r.pipe.step (r.op cfg wire op) <;> simp [pp] at edge
    subst next
    exact Nat.le_refl _
  all_goals
    split at edge
    next enabled =>
      first
      | cases edge; change r.head ≤ r.creditCandidate; omega
      | cases edge; exact Nat.le_refl _
      | cases h : wire.value cfg.peerCapacity r.book.entries.length <;> simp [h] at edge
        subst next
        exact Nat.le_refl _
    next _ => simp at edge

theorem completed_output {r : Receiver} {cfg : Inputs} {records : List Image} {pub : Nat}
    (hs : r.Sound cfg pub records) (ready : r.ready = true) :
    r.output = (orderedOutput cfg.wanted).map some ∧ (r.book.entries.map Prod.snd).Nodup := by
  have eq := hs.readyCount ready
  have bookBound : r.book.entries.length ≤ cfg.total := hs.placement.length_bound
  have bookFull : r.book.entries.length = cfg.total := by
    have issued := hs.counters.issueAfterMeta
    obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := hs.counters.shape
    omega
  refine ⟨?_, hs.placement.unique⟩
  apply List.ext_getElem?
  intro pos
  by_cases inside : pos < cfg.total
  · have coverage := Book.covers_complete hs.placement bookFull pos inside
    rw [List.mem_map] at coverage
    obtain ⟨entry, belongs, rfl⟩ := coverage
    obtain ⟨q, atQ⟩ := List.mem_iff_getElem?.mp belongs
    have qInside := (List.getElem?_eq_some_iff.mp atQ).1
    rw [hs.outputWritten q entry (by omega) atQ,
      List.getElem?_map, hs.placement.placed entry belongs]
    rfl
  · have out : r.output.length ≤ pos := by rw [hs.outputLength]; omega
    rw [List.getElem?_eq_none_iff.mpr out]
    apply Eq.symm
    apply List.getElem?_eq_none_iff.mpr
    simp [Inputs.total] at inside
    simpa using inside

#assert_proof_axioms metadata_from_peer
#assert_proof_axioms step_sound
#assert_proof_axioms completed_output

end Receiver
end JointReceiver
