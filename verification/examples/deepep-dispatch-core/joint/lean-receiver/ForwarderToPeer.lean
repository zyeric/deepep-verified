import ReceiverRuntime

namespace JointReceiver

open CommVerify.Readers

structure Forwarder where
  selection : Selector := {}
  pipe : Pipe Image := {}
  cells : List (Option Image) := []
  reported : Lanes := (0, 0)
  retired : Bool := false
  deriving Repr, DecidableEq

inductive ForwardPipeOp where
  | pullRead | pullComplete | storeIssue | storeRead | storeWrite | readObserve | fullObserve | publish
  deriving Repr, DecidableEq

inductive ForwardOp where
  | poll | metadata | pullIssue | pullObserve | report | retire
  | pipe (op : ForwardPipeOp)
  deriving Repr, DecidableEq

namespace Forwarder

def initial (cfg : Inputs) : Forwarder :=
  { cells := List.replicate cfg.peerCapacity none }

def peer (f : Forwarder) : Peer :=
  ⟨f.pipe.storeIssued, f.pipe.storeWritten, f.pipe.published, f.cells⟩

def room (f : Forwarder) (cfg : Inputs) (head : Nat) : Bool :=
  decide (f.pipe.storeIssued - head < cfg.peerCapacity)

def currentRead (f : Forwarder) (cfg : Inputs) (landing : Landing) : Option Image :=
  f.selection.active.bind fun src =>
    (f.selection.records[f.pipe.pullData.length]?).bind fun ticket =>
      (landing.link src).value cfg.rdmaCapacity ticket.ordinal

def op (f : Forwarder) (cfg : Inputs) (landing : Landing) (head : Nat) (releaseRead : Bool) :
    ForwardPipeOp → PipeOp Image
  | .pullRead => .pullRead (f.currentRead cfg landing)
  | .pullComplete => .pullComplete
  | .storeIssue => .storeIssue true (f.room cfg head)
  | .storeRead => .storeRead
  | .storeWrite => .storeWrite
  | .readObserve => .readObserve
  | .fullObserve => .fullObserve
  | .publish => if releaseRead then .publishRead else .publish

def permit (f : Forwarder) : ForwardPipeOp → Bool
  | .pullRead | .pullComplete => f.selection.active.isSome
  | .publish =>
    match f.selection.records[f.pipe.published]? with
    | none => true
    | some img => decide (img.ordinal < f.reported.get img.source)
  | _ => true

def install (f : Forwarder) (cfg : Inputs) : List (Option Image) :=
  f.cells.set (f.pipe.storeWritten % cfg.peerCapacity) (f.pipe.storeData[f.pipe.storeWritten]?.getD none)

def forwardPipe (f : Forwarder) (cfg : Inputs) (landing : Landing) (head : Nat) (releaseRead : Bool)
    (action : ForwardPipeOp) : Option Forwarder :=
  if f.permit action then
    (f.pipe.step (f.op cfg landing head releaseRead action)).map fun pp =>
      { f with
        pipe := pp
        cells := if action = .storeWrite then f.install cfg else f.cells }
  else none

def pendingOrdinals (f : Forwarder) (src : Fin 2) : List Nat :=
  (f.selection.records.drop f.pipe.readObserved).filterMap fun img =>
    if img.source = src then some img.ordinal else none

def reportable (f : Forwarder) (src : Fin 2) : Nat :=
  beforePending (f.selection.cursors.get src) (f.pendingOrdinals src)

def reports (f : Forwarder) : Lanes :=
  (max (f.reported.get 0) (f.reportable 0), max (f.reported.get 1) (f.reportable 1))

def procIssue (f : Forwarder) (landing : Landing) : PipeOp Image :=
  .pullIssue (f.selection.active.any fun src =>
    decide (f.selection.cursors.get src < (landing.link src).published))

def step (f : Forwarder) (cfg : Inputs) (landing : Landing) (head : Nat) (releaseRead : Bool) :
    ForwardOp → Option Forwarder
  | .poll =>
    if f.retired then none
    else (f.selection.step cfg landing (.poll (f.room cfg head))).map fun sel => { f with selection := sel }
  | .metadata =>
    (f.selection.step cfg landing .skip).map fun sel => { f with selection := sel }
  | .pullIssue => do
    let sel ← f.selection.step cfg landing .issue
    let pp ← f.pipe.step (f.procIssue landing)
    return { f with selection := sel, pipe := pp }
  | .pullObserve => do
    let sel ← f.selection.step cfg landing .observe
    let pp ← f.pipe.step .pullObserve
    return { f with selection := sel, pipe := pp }
  | .report =>
    if f.retired = false ∧ f.reports ≠ f.reported then some { f with reported := f.reports } else none
  | .retire =>
    if f.retired = false ∧
        f.selection.cursors.get 0 = (cfg.stream 0).length ∧ f.reported.get 0 = (cfg.stream 0).length ∧
        f.selection.cursors.get 1 = (cfg.stream 1).length ∧ f.reported.get 1 = (cfg.stream 1).length ∧
        f.pipe.published = cfg.total ∧ f.pipe.readObserved = cfg.total then
      some { f with retired := true }
    else none
  | .pipe action => f.forwardPipe cfg landing head releaseRead action

/-- The sampled head never includes an input that still has a matching
forwarder store-read wait outstanding. This is stronger than cursor bound. -/
def ReportSound (f : Forwarder) : Prop :=
  ∀ src, f.reported.get src ≤ f.selection.cursors.get src ∧
    ∀ img ∈ f.selection.records.drop f.pipe.readObserved, img.source = src →
      f.reported.get src ≤ img.ordinal

theorem report_iff (f : Forwarder) (src : Fin 2) :
    f.reported.get src ≤ f.reportable src ↔
      f.reported.get src ≤ f.selection.cursors.get src ∧
        ∀ img ∈ f.selection.records.drop f.pipe.readObserved, img.source = src →
          f.reported.get src ≤ img.ordinal := by
  rw [reportable, le_beforePending_iff, pendingOrdinals]
  constructor
  · intro ⟨cursor, rest⟩
    exact ⟨cursor, fun img hin tag => rest _ (List.mem_filterMap.mpr ⟨img, hin, by simp [tag]⟩)⟩
  · intro ⟨cursor, rest⟩
    refine ⟨cursor, ?_⟩
    intro ordinal hin
    obtain ⟨img, inTail, picked⟩ := List.mem_filterMap.mp hin
    split at picked
    next tag =>
      cases picked
      exact rest img inTail tag
    next _ => contradiction

theorem publication_after_matching_wait {f : Forwarder} (reports : f.ReportSound)
    {q : Nat} {img : Image} (atQ : f.selection.records[q]? = some img)
    (reported : img.ordinal < f.reported.get img.source) : q < f.pipe.readObserved := by
  by_cases earlier : q < f.pipe.readObserved
  · exact earlier
  · have inTail : img ∈ f.selection.records.drop f.pipe.readObserved := by
      apply List.mem_iff_getElem?.mpr
      refine ⟨q - f.pipe.readObserved, ?_⟩
      rwa [List.getElem?_drop, show f.pipe.readObserved + (q - f.pipe.readObserved) = q by omega]
    have cannot := (reports img.source).2 img inTail rfl
    omega

structure Sound (f : Forwarder) (cfg : Inputs) (landing : Landing) (head : Nat) : Prop where
  selector : f.selection.Sound cfg landing
  shape : f.pipe.Shape
  payload : f.pipe.Data fun q => f.selection.records[q]?
  issued : f.selection.records.length = f.pipe.pullIssued
  pending : f.selection.pending = true ↔ f.pipe.pullObserved < f.pipe.pullIssued
  peerLive : f.peer.Live cfg.peerCapacity head f.selection.records
  reportsValid : f.ReportSound
  retiredDone : f.retired = true → ∀ src, f.selection.cursors.get src = (cfg.stream src).length

theorem initial_sound (cfg : Inputs) : (initial cfg).Sound cfg (Landing.initial cfg) 0 := by
  refine ⟨Selector.initial_sound cfg, Pipe.initial_shape, Pipe.initial_data _, rfl, ?_, ?_, ?_, ?_⟩
  · simp [initial]
  · simp [initial, peer, Peer.Live]
  · intro src
    simp [initial]
  · simp [initial]

theorem landing_refresh {f : Forwarder} {cfg : Inputs} {old new : Landing} {head : Nat}
    (hs : f.Sound cfg old head) (mono : ∀ src, (old.link src).published ≤ (new.link src).published) :
    f.Sound cfg new head :=
  { hs with selector := Selector.refresh hs.selector mono }

theorem head_refresh {f : Forwarder} {cfg : Inputs} {landing : Landing} {head next : Nat}
    (hs : f.Sound cfg landing head) (mono : head ≤ next) (bound : next ≤ f.pipe.published) :
    f.Sound cfg landing next := by
  obtain ⟨old, afterWrite, wrote, room, supply, len, cells⟩ := hs.peerLive
  exact { hs with peerLive :=
    ⟨bound, afterWrite, wrote, by omega, supply, len, fun q lo hi => cells q (Nat.le_trans mono lo) hi⟩ }

private theorem settled_read {f : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    (hs : f.Sound cfg landing head) (well : cfg.WellFormed)
    (provider : f.selection.Provider cfg landing) (issued : f.pipe.pullData.length < f.pipe.pullIssued) :
    f.currentRead cfg landing = f.selection.records[f.pipe.pullData.length]? := by
  obtain ⟨a,b,c,d,e,g,j,k,l,m,n,p⟩ := hs.shape
  have inFlight : f.selection.pending = true := hs.pending.mpr (by omega)
  have q : f.pipe.pullData.length + 1 = f.selection.records.length := by
    have count := hs.issued
    omega
  cases active : f.selection.active with
  | none => have contrad := hs.selector.busyActive inFlight; simp [active] at contrad
  | some src =>
    have this := hs.selector.pendingImage src inFlight active
    have last : f.selection.records[f.pipe.pullData.length]? = f.selection.records.getLast? := by
      rw [List.getLast?_eq_getElem?]
      congr
      omega
    have ident : f.selection.records[f.pipe.pullData.length]? = (cfg.stream src)[f.selection.cursors.get src]? :=
      last.trans this
    cases image : (cfg.stream src)[f.selection.cursors.get src]? with
    | none =>
      have below := hs.selector.activeBelow src active
      have bound := (provider.live src).1
      have larger := List.getElem?_eq_none_iff.mp image
      omega
    | some img =>
      have ordinal := (well.2.2 _ _ _ image).2
      have known : f.selection.records[f.pipe.pullData.length]? = some img := ident.trans image
      have cell := Selector.live_active hs.selector provider active
      simp [currentRead, active, known, ordinal]
      exact cell.trans image

private theorem refreshed_report {f : Forwarder} (safe : f.ReportSound) :
    ({ f with reported := f.reports } : Forwarder).ReportSound := by
  intro src
  have old := safe src
  have bound := (le_beforePending_iff.mp (Nat.le_refl (f.reportable src)))
  have both : f.reports.get src = max (f.reported.get src) (f.reportable src) := by
    rcases source_cases src with rfl | rfl <;> simp [reports]
  rw [both]
  refine ⟨Nat.max_le.mpr ⟨old.1, bound.1⟩, ?_⟩
  intro img atTail tag
  exact Nat.max_le.mpr ⟨old.2 img atTail tag, bound.2 _ (List.mem_filterMap.mpr ⟨img, atTail, by simp [tag]⟩)⟩

private theorem extend_report {f : Forwarder} {image : Image} {next : Selector} {newPipe : Pipe Image}
    (safe : f.ReportSound) (records : next.records = f.selection.records ++ [image])
    (cursor : next.cursors = f.selection.cursors) (waits : newPipe.readObserved = f.pipe.readObserved)
    (ordinal : image.ordinal = f.selection.cursors.get image.source) :
    ({ f with selection := next, pipe := newPipe } : Forwarder).ReportSound := by
  intro src
  have old := safe src
  constructor
  · simpa [cursor] using old.1
  · intro img atTail tag
    change img ∈ next.records.drop newPipe.readObserved at atTail
    rw [records, waits, List.drop_append, List.mem_append] at atTail
    rcases atTail with prev | fresh
    · exact old.2 img prev tag
    · have appended := List.mem_of_mem_drop fresh
      have equal : img = image := List.mem_singleton.mp appended
      subst img
      rw [ordinal, tag]
      exact old.1

private theorem push_peer {f : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    (hs : f.Sound cfg landing head) (well : cfg.WellFormed)
    (writes : f.pipe.storeWritten < f.pipe.storeData.length) :
    ({ f.peer with written := f.pipe.storeWritten + 1, cells := f.install cfg } : Peer).Live
      cfg.peerCapacity head f.selection.records := by
  obtain ⟨h0,h1,h2,h3,h4,h5,contents⟩ := hs.peerLive
  change head ≤ f.pipe.published at h0
  change f.pipe.published ≤ f.pipe.storeWritten at h1
  change f.pipe.storeWritten ≤ f.pipe.storeIssued at h2
  change f.pipe.storeIssued ≤ head + cfg.peerCapacity at h3
  change f.pipe.storeIssued ≤ f.selection.records.length at h4
  change f.cells.length = cfg.peerCapacity at h5
  have shape := hs.shape
  obtain ⟨a,b,c,d,e,g,i,j,k,l,m,n⟩ := shape
  have slot := Nat.mod_lt f.pipe.storeWritten well.2.1
  have byte := hs.payload.2.1 _ writes
  refine ⟨h0, by change f.pipe.published ≤ f.pipe.storeWritten + 1; omega,
    by change f.pipe.storeWritten + 1 ≤ f.pipe.storeIssued; omega, h3, h4, ?_, ?_⟩
  · simp [install, h5]
  · intro q lo hi
    change q < f.pipe.storeWritten + 1 at hi
    by_cases same : q = f.pipe.storeWritten
    · subst q
      have inside : f.pipe.storeWritten % cfg.peerCapacity < f.cells.length := by omega
      simp [Peer.value, install, List.getElem?_set_self inside, byte]
    · have earlier : q < f.pipe.storeWritten := by omega
      have different : f.pipe.storeWritten % cfg.peerCapacity ≠ q % cfg.peerCapacity := by
        intro sameSlot
        have room : f.pipe.storeWritten - head < cfg.peerCapacity := by omega
        have lost := previousAtSlot_lt_credit earlier sameSlot.symm room
        omega
      have retained := contents q lo earlier
      simpa [Peer.value, peer, install, List.getElem?_set_ne different] using retained

private theorem ordinary_pipe {f : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    {action : ForwardPipeOp} {next : Pipe Image} (hs : f.Sound cfg landing head)
    (well : cfg.WellFormed) (provider : f.selection.Provider cfg landing)
    (edge : f.pipe.step (f.op cfg landing head false action) = some next) :
    ({ f with pipe := next, cells := if action = .storeWrite then f.install cfg else f.cells } :
      Forwarder).Sound cfg landing head ∧ f.pipe.published ≤ next.published := by
  have shape := Pipe.shape_step hs.shape edge (by cases action <;> simp [op])
  have data := Pipe.data_step hs.shape hs.payload (by
    cases action <;> try trivial
    simp only [op, Pipe.step] at edge
    split at edge
    next issued => exact settled_read hs well provider issued
    next _ => simp at edge) edge
  have p := hs.pending
  have r := hs.reportsValid
  have count := hs.issued
  have ⟨a,b,c,d,e,g,i,j,k,l,m,n⟩ := hs.shape
  have limits :
      next.pullIssued = f.pipe.pullIssued ∧ next.pullObserved = f.pipe.pullObserved ∧
      f.pipe.readObserved ≤ next.readObserved ∧ f.pipe.published ≤ next.published := by
    cases action <;> simp only [op, Bool.false_eq_true, ite_false, Pipe.step] at edge
    all_goals
      split at edge
      next guard => cases edge; simp
      next _ => simp at edge
  obtain ⟨issued, observed, waited, pub⟩ := limits
  refine ⟨⟨hs.selector, shape, data, count.trans issued.symm, ?_, ?_, ?_, hs.retiredDone⟩, pub⟩
  · simpa [issued, observed] using p
  · have old := hs.peerLive
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := old
    have previous : f.pipe.storeIssued ≤ head + cfg.peerCapacity := h3
    have before : head ≤ f.pipe.published := h0
    have ⟨na,nb,nc,nd,ne,ng,ni,nj,nk,nl,nm,nn⟩ := shape
    cases action <;> simp only [op, Bool.false_eq_true, ite_false, Pipe.step] at edge
    all_goals
      split at edge
      next guard =>
        cases edge
        first
        | exact hs.peerLive
        | exact push_peer hs well guard
        | refine ⟨?_, ?_, ?_, ?_, ?_, h5, h6⟩
          all_goals
            simp only [peer] at *
            try simp [room] at guard
            omega
      next _ => simp at edge
  · intro src
    have old := r src
    refine ⟨old.1, fun img inNew tag => old.2 img ?_ tag⟩
    change img ∈ f.selection.records.drop next.readObserved at inNew
    exact List.Sublist.subset (List.drop_sublist_drop_left _ waited) inNew

structure Advances (f t : Forwarder) : Prop where
  records : f.selection.records <+: t.selection.records
  pub : f.pipe.published ≤ t.pipe.published
  cursor : ∀ src, f.selection.cursors.get src ≤ t.selection.cursors.get src

private theorem retirement_persists {f : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    {sel : Selector} (hs : f.Sound cfg landing head) (new : sel.Sound cfg landing)
    (mono : ∀ src, f.selection.cursors.get src ≤ sel.cursors.get src) :
    f.retired = true → ∀ src, sel.cursors.get src = (cfg.stream src).length := by
  intro retired src
  have after := mono src
  have before := hs.retiredDone retired src
  have inside := new.inRange src
  unfold Selector.scanned at inside
  omega

private theorem unchanged_records_report {f : Forwarder} {sel : Selector} {next : Pipe Image}
    (hs : f.ReportSound) (records : sel.records = f.selection.records)
    (waits : next.readObserved = f.pipe.readObserved)
    (mono : ∀ src, f.selection.cursors.get src ≤ sel.cursors.get src) :
    ({ f with selection := sel, pipe := next } : Forwarder).ReportSound := by
  intro src
  have old := hs src
  refine ⟨Nat.le_trans old.1 (mono src), ?_⟩
  intro img inNew tag
  change img ∈ sel.records.drop next.readObserved at inNew
  rw [records, waits] at inNew
  exact old.2 img inNew tag

private theorem extend_peer {f : Forwarder} {cfg : Inputs} {head : Nat} {records : List Image}
    (live : f.peer.Live cfg.peerCapacity head f.selection.records)
    (pref : f.selection.records <+: records) : f.peer.Live cfg.peerCapacity head records := by
  obtain ⟨a,b,c,d,e,g,cell⟩ := live
  refine ⟨a,b,c,d,Nat.le_trans e pref.length_le,g,fun q lo hi => ?_⟩
  rw [cell q lo hi]
  exact prefix_lookup pref (by omega)

private theorem after_poll {f : Forwarder} {sel : Selector} {cfg : Inputs} {landing : Landing}
    {head : Nat} {room : Bool} (hs : f.Sound cfg landing head) (well : cfg.WellFormed)
    (provider : f.selection.Provider cfg landing)
    (edge : f.selection.step cfg landing (.poll room) = some sel) :
    ({ f with selection := sel } : Forwarder).Sound cfg landing head ∧ f.Advances { f with selection := sel } := by
  have sound := Selector.step_sound hs.selector provider well edge
  have mono := Selector.monotone edge
  have effect := Selector.step_effect edge
  obtain ⟨equal, _⟩ := effect
  rw [equal] at sound ⊢
  exact ⟨⟨sound, hs.shape, hs.payload, hs.issued, hs.pending, hs.peerLive, hs.reportsValid, hs.retiredDone⟩,
    ⟨List.prefix_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩

private theorem after_skip {f : Forwarder} {sel : Selector} {cfg : Inputs} {landing : Landing}
    {head : Nat} (hs : f.Sound cfg landing head) (well : cfg.WellFormed)
    (provider : f.selection.Provider cfg landing)
    (edge : f.selection.step cfg landing .skip = some sel) :
    ({ f with selection := sel } : Forwarder).Sound cfg landing head ∧ f.Advances { f with selection := sel } := by
  have sound := Selector.step_sound hs.selector provider well edge
  have mono := Selector.monotone edge
  have retired := retirement_persists hs sound mono
  obtain ⟨src, _, _, rfl⟩ := Selector.step_effect edge
  refine ⟨⟨sound, hs.shape, hs.payload, hs.issued, hs.pending, hs.peerLive, ?_, retired⟩,
    ⟨List.prefix_refl _, Nat.le_refl _, mono⟩⟩
  exact unchanged_records_report hs.reportsValid rfl rfl mono

private theorem after_issue {f : Forwarder} {sel : Selector} {pp : Pipe Image}
    {cfg : Inputs} {landing : Landing} {head : Nat} (hs : f.Sound cfg landing head)
    (well : cfg.WellFormed) (provider : f.selection.Provider cfg landing)
    (edge : f.selection.step cfg landing .issue = some sel)
    (pipeStep : f.pipe.step (f.procIssue landing) = some pp) :
    ({ f with selection := sel, pipe := pp } : Forwarder).Sound cfg landing head ∧
      f.Advances { f with selection := sel, pipe := pp } := by
  have sound := Selector.step_sound hs.selector provider well edge
  have mono := Selector.monotone edge
  have retired := retirement_persists hs sound mono
  obtain ⟨src,img,active,idle,imgAt,rfl⟩ := Selector.step_effect edge
  have pos := well.2.2 src _ img imgAt
  have pref : f.selection.records <+: f.selection.records ++ [img] := List.prefix_append _ _
  have data := Pipe.data_extend hs.shape hs.payload (next := fun q => (f.selection.records ++ [img])[q]?)
    fun q inside => (List.getElem?_append_left (by rwa [hs.issued])).symm
  have payload := Pipe.data_step hs.shape data (by trivial : f.pipe.ReadInput _ (f.procIssue landing)) pipeStep
  have shape := Pipe.shape_step hs.shape pipeStep (by simp [procIssue])
  simp only [procIssue, Pipe.step] at pipeStep
  split at pipeStep
  next guard =>
    cases pipeStep
    refine ⟨⟨sound, shape, payload, ?_, ?_, extend_peer (f := f) hs.peerLive pref, ?_, retired⟩,
      ⟨pref, Nat.le_refl _, mono⟩⟩
    · simp [hs.issued]
    · change true = true ↔ f.pipe.pullObserved < f.pipe.pullIssued + 1
      simp [guard.2.1]
    · exact extend_report (next := { f.selection with pending := true, records := f.selection.records ++ [img] })
        (newPipe := { f.pipe with pullIssued := f.pipe.pullIssued + 1 })
        hs.reportsValid rfl rfl rfl (by rw [pos.1, pos.2])
  next _ => simp at pipeStep

private theorem after_observe {f : Forwarder} {sel : Selector} {pp : Pipe Image}
    {cfg : Inputs} {landing : Landing} {head : Nat} (hs : f.Sound cfg landing head)
    (well : cfg.WellFormed) (provider : f.selection.Provider cfg landing)
    (edge : f.selection.step cfg landing .observe = some sel)
    (pipeStep : f.pipe.step .pullObserve = some pp) :
    ({ f with selection := sel, pipe := pp } : Forwarder).Sound cfg landing head ∧
      f.Advances { f with selection := sel, pipe := pp } := by
  have sound := Selector.step_sound hs.selector provider well edge
  have mono := Selector.monotone edge
  have retired := retirement_persists hs sound mono
  have payload := Pipe.data_step (op := .pullObserve) hs.shape hs.payload trivial pipeStep
  have shape := Pipe.shape_step (op := .pullObserve) hs.shape pipeStep (by decide)
  obtain ⟨src,active,inFlight,rfl⟩ := Selector.step_effect edge
  have issued := hs.pending.mp inFlight
  have ⟨a,b,c,d,e,g,j,k,l,m,n,p⟩ := hs.shape
  simp only [Pipe.step] at pipeStep
  split at pipeStep
  next guard =>
    cases pipeStep
    refine ⟨⟨sound, shape, payload, hs.issued, ?_, hs.peerLive, ?_, retired⟩,
      ⟨List.prefix_refl _, Nat.le_refl _, mono⟩⟩
    · change false = true ↔ f.pipe.pullObserved + 1 < f.pipe.pullIssued
      simp
      omega
    · exact unchanged_records_report
        (sel := { f.selection with
          cursors := f.selection.cursors.set src (f.selection.cursors.get src + 1)
          active := none
          pending := false })
        (next := { f.pipe with pullObserved := f.pipe.pullObserved + 1 }) hs.reportsValid rfl rfl mono
  next _ => simp at pipeStep

theorem step_sound {f t : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    {action : ForwardOp} (hs : f.Sound cfg landing head) (well : cfg.WellFormed)
    (provider : f.selection.Provider cfg landing)
    (edge : f.step cfg landing head false action = some t) :
    t.Sound cfg landing head ∧ f.Advances t := by
  cases action with
  | poll =>
    simp only [step] at edge
    split at edge
    next _ => simp at edge
    next _ =>
      cases selected : f.selection.step cfg landing (.poll (f.room cfg head)) with
      | none => simp [selected] at edge
      | some sel =>
        simp only [selected, Option.map_some, Option.some.injEq] at edge
        subst t
        exact after_poll hs well provider selected
  | metadata =>
    simp only [step] at edge
    cases selected : f.selection.step cfg landing .skip with
    | none => simp [selected] at edge
    | some sel =>
      simp only [selected, Option.map_some, Option.some.injEq] at edge
      subst t
      exact after_skip hs well provider selected
  | pullIssue =>
    cases selected : f.selection.step cfg landing .issue with
    | none => simp [step, selected] at edge
    | some sel =>
      cases piped : f.pipe.step (f.procIssue landing) with
      | none => simp [step, selected, piped] at edge
      | some pp =>
        simp [step, selected, piped] at edge
        subst t
        exact after_issue hs well provider selected piped
  | pullObserve =>
    cases selected : f.selection.step cfg landing .observe with
    | none => simp [step, selected] at edge
    | some sel =>
      cases piped : f.pipe.step .pullObserve with
      | none => simp [step, selected, piped] at edge
      | some pp =>
        simp [step, selected, piped] at edge
        subst t
        exact after_observe hs well provider selected piped
  | report =>
    simp only [step] at edge
    split at edge
    next _ =>
      cases edge
      exact ⟨{ hs with reportsValid := refreshed_report hs.reportsValid },
        ⟨List.prefix_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩
    next _ => simp at edge
  | retire =>
    simp only [step] at edge
    split at edge
    next ready =>
      cases edge
      have ended : ∀ src, f.selection.cursors.get src = (cfg.stream src).length := by
        intro src
        rcases source_cases src with rfl | rfl
        · exact ready.2.1
        · exact ready.2.2.2.1
      exact ⟨{ hs with retiredDone := fun _ => ended }, ⟨List.prefix_refl _, Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩
    next _ => simp at edge
  | pipe action =>
    unfold step at edge
    change f.forwardPipe cfg landing head false action = some t at edge
    unfold forwardPipe at edge
    split at edge
    next _ =>
      cases piped : f.pipe.step (f.op cfg landing head false action) with
      | none => simp [piped] at edge
      | some pp =>
        simp only [piped, Option.map_some, Option.some.injEq] at edge
        subst t
        obtain ⟨safe,pub⟩ := ordinary_pipe hs well provider piped
        exact ⟨safe, ⟨List.prefix_refl _, pub, fun _ => Nat.le_refl _⟩⟩
    next _ => simp at edge

/-- Links the source-specific report in the actual enabled publish branch
back to the corresponding merged store-read wait. -/
theorem enabled_publish_waited {f t : Forwarder} {cfg : Inputs} {landing : Landing} {head : Nat}
    (hs : f.Sound cfg landing head)
    (edge : f.step cfg landing head false (.pipe .publish) = some t) :
    ∃ img, f.selection.records[f.pipe.published]? = some img ∧
      img.ordinal < f.reported.get img.source ∧ f.pipe.published < f.pipe.readObserved := by
  by_cases permitted : f.permit .publish = true
  · by_cases enabled : f.pipe.published < f.pipe.fullObserved
    · obtain ⟨a,b,c,d,e,g,i,j,k,l,m,n⟩ := hs.shape
      have count := hs.issued
      have inside : f.pipe.published < f.selection.records.length := by omega
      let img := f.selection.records[f.pipe.published]
      have atQ : f.selection.records[f.pipe.published]? = some img := List.getElem?_eq_getElem inside
      have reported : img.ordinal < f.reported.get img.source := by
        simpa [permit, atQ] using permitted
      exact ⟨img, atQ, reported, publication_after_matching_wait hs.reportsValid atQ reported⟩
    · simp [step, forwardPipe, permitted, op, Pipe.step, enabled] at edge
  · simp [step, forwardPipe, permitted] at edge

#assert_proof_axioms publication_after_matching_wait
#assert_proof_axioms push_peer
#assert_proof_axioms step_sound
#assert_proof_axioms enabled_publish_waited

end Forwarder
end JointReceiver
