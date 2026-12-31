import JointDelivery
import DeepEPSenderWindow

namespace JointSender

open JointReceiver
open CommVerify.Completion (bind)

abbrev Warp := Fin 7

inductive Phase where
  | idle | first | second | packed | locked | reported | done
  deriving Repr, DecidableEq

namespace Phase
def fields : Phase → Nat
  | .idle => 0
  | .first => 1
  | .second => 2
  | _ => 3

def isReported : Phase → Bool
  | .reported | .done => true
  | _ => false

def holdsLock : Phase → Bool
  | .locked | .reported => true
  | _ => false
end Phase

structure Payload where
  source : Fin 2
  token : Nat
  deriving Repr, DecidableEq

structure SourceMeta where
  source : Fin 2
  mask : Nat
  ordinal : Nat
  deriving Repr, DecidableEq

/-- A slot has three independently assigned values. An unfinished slot is
observable through its actual fields and can reach an unguarded capture. -/
structure Cell where
  first : Option Payload := none
  second : Option Payload := none
  control : Option SourceMeta := none
  deriving Repr, DecidableEq

namespace Cell

def payload (img : Image) : Payload := ⟨img.source, img.token⟩
def metadata (img : Image) : SourceMeta := ⟨img.source, img.mask, img.ordinal⟩

def expected (phase : Phase) (img : Image) : Cell :=
  let part := some (payload img)
  match phase with
  | .idle => {}
  | .first => ⟨part, none, none⟩
  | .second => ⟨part, part, none⟩
  | _ => ⟨part, part, some (metadata img)⟩

def image (c : Cell) : Option Image := do
  let first ← c.first
  let second ← c.second
  let control ← c.control
  if first = second then return ⟨control.source, first.token, control.mask, control.ordinal⟩
  else none

theorem image_complete (phase : Phase) (img : Image) (full : phase.fields = 3) :
    (expected phase img).image = some img := by
  cases phase <;> simp_all [Phase.fields, expected, image, payload, metadata]

end Cell

structure Config where
  records : List Image
  capacity : Nat

namespace Config
def owner (cfg : Config) (ticket : Nat) : Warp :=
  Fin.ofNat 7 ((cfg.records[ticket]?.map Image.token).getD 0)

/-- Every occurrence comes from the dense ordinal table, but the owning
warp is determined by the original input token. -/
def work (cfg : Config) (w : Warp) : List Nat :=
  (List.range cfg.records.length).filter fun ticket => cfg.owner ticket == w

theorem work_in_range {cfg : Config} {w : Warp} {i ticket : Nat}
    (h : (cfg.work w)[i]? = some ticket) : ticket < cfg.records.length := by
  have mem : ticket ∈ cfg.work w := List.mem_iff_getElem?.mpr ⟨_, h⟩
  exact List.mem_range.mp (List.mem_filter.mp mem).1

theorem work_unique {cfg : Config} {w v : Warp} {i j ticket : Nat}
    (h : (cfg.work w)[i]? = some ticket) (other : (cfg.work v)[j]? = some ticket) :
    w = v ∧ i = j := by
  have owns {warp : Warp} {index : Nat} (known : (cfg.work warp)[index]? = some ticket) :
      cfg.owner ticket = warp := by
    have mem : ticket ∈ cfg.work warp := List.mem_iff_getElem?.mpr ⟨_, known⟩
    exact beq_iff_eq.mp (List.mem_filter.mp mem).2
  have same := (owns h).symm.trans (owns other)
  subst v
  have distinct : (cfg.work w).Nodup :=
    (List.filter_sublist ..).nodup List.nodup_range
  exact ⟨rfl, distinct.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp h).1 (h.trans other.symm)⟩
end Config

structure State where
  phase : Nat → Phase := fun _ => .idle
  next : Warp → Nat := fun _ => 0
  lock : Option Warp := none
  board : DeepEPSenderWindow.Window := {}
  slots : List Cell := []

inductive Mode where
  | good | earlyReady | wrongTag | wrongSecond | staleGeneration
  deriving Repr, DecidableEq

namespace State
def initial (cfg : Config) : State :=
  { slots := List.replicate cfg.capacity {} }

def ticket (s : State) (cfg : Config) (w : Warp) : Option Nat :=
  (cfg.work w)[s.next w]?

def current (s : State) (cfg : Config) (w : Warp) : Phase :=
  (s.ticket cfg w).elim .idle s.phase

def read (s : State) (cfg : Config) (q : Nat) : Cell :=
  s.slots.getD (q % cfg.capacity) {}

def source (s : State) : List (Option Image) := s.slots.map Cell.image

def move (s : State) (q : Nat) (phase : Phase) : State :=
  { s with phase := bind s.phase q phase }

def write (s : State) (cfg : Config) (q : Nat) (phase : Phase) (cell : Cell) : State :=
  { s.move q phase with slots := s.slots.set (q % cfg.capacity) cell }

def release (s : State) (w : Warp) (q : Nat) : State :=
  { s.move q .done with
    lock := none
    next := bind s.next w (s.next w + 1) }

def firstCell (s : State) (cfg : Config) (mode : Mode) (q : Nat) (img : Image) : Cell :=
  if mode = .staleGeneration ∧ cfg.capacity ≤ q then s.read cfg q
  else { first := some (Cell.payload img) }

def secondCell (s : State) (cfg : Config) (mode : Mode) (q : Nat) (img : Image) : Cell :=
  if mode = .staleGeneration ∧ cfg.capacity ≤ q then s.read cfg q
  else
    let p := Cell.payload img
    { first := (s.read cfg q).first
      second := some (if mode = .wrongSecond then { p with token := p.token + 1 } else p) }

def finalCell (s : State) (cfg : Config) (mode : Mode) (q : Nat) (img : Image) : Cell :=
  if mode = .staleGeneration ∧ cfg.capacity ≤ q then s.read cfg q
  else
    let p := Cell.metadata img
    { s.read cfg q with control := some (if mode = .wrongTag then { p with source := p.source + 1 } else p) }

def step (s : State) (cfg : Config) (head : Nat) (mode : Mode) (w : Warp) : Option State := do
  let q ← s.ticket cfg w
  let img ← cfg.records[q]?
  match s.phase q with
  | .idle =>
    if q - head < cfg.capacity then return s.write cfg q .first (s.firstCell cfg mode q img)
    else none
  | .first =>
    if mode = .earlyReady then return s.move q .packed
    else return s.write cfg q .second (s.secondCell cfg mode q img)
  | .second => return s.write cfg q .packed (s.finalCell cfg mode q img)
  | .packed =>
    if s.lock.isNone then return { s.move q .locked with lock := some w }
    else none
  | .locked =>
    if 32 ≤ q - s.board.ready then return { s.move q .packed with lock := none }
    else
      let board ← DeepEPSenderWindow.report 32 s.board q
      return { s.move q .reported with board := board }
  | .reported => return s.release w q
  | .done => none

def Packed (s : State) (q : Nat) : Prop := (s.phase q).fields = 3

/-- Formats a projected warp phase after the last work item as idle, as
the canonical release clears the phase register when it advances next. -/
structure WorkProgress (next : Warp → Nat) (phase : Nat → Phase) (cfg : Config) : Prop where
  bound : ∀ w, next w ≤ (cfg.work w).length
  past : ∀ w i q, (cfg.work w)[i]? = some q → i < next w → phase q = .done
  future : ∀ w i q, (cfg.work w)[i]? = some q → next w < i → phase q = .idle
  current : ∀ w q, (cfg.work w)[next w]? = some q → phase q ≠ .done

def WorkSound (s : State) (cfg : Config) : Prop := WorkProgress s.next s.phase cfg

structure Sound (s : State) (cfg : Config) (head : Nat) : Prop where
  work : s.WorkSound cfg
  lockValid : ∀ w, (s.current cfg w).holdsLock = true ↔ s.lock = some w
  scoreboard : ∀ q, s.board.covers q ↔ (s.phase q).isReported = true
  recent : ∀ q, s.phase q ≠ .idle → q < cfg.records.length ∧ q < head + cfg.capacity
  slotCount : s.slots.length = cfg.capacity
  bytes : ∀ q img, cfg.records[q]? = some img → head ≤ q → s.phase q ≠ .idle →
    s.read cfg q = Cell.expected (s.phase q) img

theorem initial_sound (cfg : Config) (head : Nat) : (initial cfg).Sound cfg head := by
  refine ⟨⟨by simp [initial], by simp [initial], by simp [initial], by simp [initial]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    change (Option.elim ((initial cfg).ticket cfg w) Phase.idle (fun _ => Phase.idle)).holdsLock = true ↔ none = some w
    cases (initial cfg).ticket cfg w <;> simp [Phase.holdsLock]
  · simp [initial, DeepEPSenderWindow.Window.covers, Phase.isReported]
  · simp [initial]
  · simp [initial]
  · simp [initial]

theorem head_progress {s : State} {cfg : Config} {old new : Nat} (ok : s.Sound cfg old)
    (mono : old ≤ new) : s.Sound cfg new :=
  { ok with
    recent := fun q used => ⟨(ok.recent q used).1, Nat.lt_of_lt_of_le (ok.recent q used).2 (by omega)⟩
    bytes := fun q img atQ lo used => ok.bytes q img atQ (Nat.le_trans mono lo) used }

theorem packed_through_ready {s : State} {cfg : Config} {head : Nat} (hs : s.Sound cfg head) :
    ∀ q, q < s.board.ready → s.Packed q := by
  intro q ready
  have packed := (hs.scoreboard q).mp (.inl ready)
  unfold Packed
  cases h : s.phase q <;> simp_all [Phase.fields, Phase.isReported]

theorem available_ready {s : State} {cfg : Config} {head : Nat} (hs : s.Sound cfg head) :
    s.board.ready ≤ cfg.records.length ∧ s.board.ready ≤ head + cfg.capacity := by
  apply RDMADelivery.State.ready_bound (packed_through_ready hs)
  · intro q full
    exact (hs.recent q (by intro empty; simp [Packed, empty, Phase.fields] at full)).2
  · intro q full
    exact (hs.recent q (by intro empty; simp [Packed, empty, Phase.fields] at full)).1

theorem old_head_before_unreported {s : State} {cfg : Config} {head q : Nat}
    (hs : s.Sound cfg head) (bound : head ≤ s.board.ready) (unreported : (s.phase q).isReported = false) :
    head ≤ q := by
  have h : s.board.ready ≤ q := by
    by_cases late : q < s.board.ready
    · have bad := (hs.scoreboard q).mp (.inl late)
      simp [unreported] at bad
    · omega
  omega

theorem packed_cell {s : State} {cfg : Config} {head q : Nat} (hs : s.Sound cfg head)
    (full : s.Packed q) (live : head ≤ q) :
    ∃ img, cfg.records[q]? = some img ∧ s.read cfg q = Cell.expected .packed img := by
  have nonempty : s.phase q ≠ .idle := by intro h; simp [Packed, h, Phase.fields] at full
  have valid := (hs.recent q nonempty).1
  let img := cfg.records[q]
  have atQ : cfg.records[q]? = some img := List.getElem?_eq_getElem valid
  have content := hs.bytes q img atQ live nonempty
  refine ⟨img, atQ, ?_⟩
  cases phase : s.phase q <;> simp_all [Packed, Phase.fields, Cell.expected]

theorem packed_slot {s : State} {cfg : Config} {head q : Nat} (hs : s.Sound cfg head)
    (full : s.Packed q) (live : head ≤ q) :
    RDMADelivery.atSlot s.source cfg.capacity q = cfg.records[q]? := by
  have pos : q % cfg.capacity < s.slots.length := by
    have size := hs.slotCount
    by_cases positive : 0 < cfg.capacity
    · rw [size]; exact Nat.mod_lt _ positive
    · have started : s.phase q ≠ .idle := by intro h; simp [Packed, h, Phase.fields] at full
      have impossible := (hs.recent q started).2
      omega
  obtain ⟨img, atQ, content⟩ := packed_cell hs full live
  have raw : s.slots[q % cfg.capacity]? = some (s.read cfg q) := by
    simp [read, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem pos]
  simp [RDMADelivery.atSlot, source, raw, content, Cell.image_complete .packed img rfl, atQ]

@[simp] theorem move_phase (s : State) (q : Nat) (p : Phase) (atQ : Nat) :
    (s.move q p).phase atQ = if atQ = q then p else s.phase atQ := rfl

private theorem current_moved {s : State} {cfg : Config} {w : Warp} {q : Nat}
    (focus : s.ticket cfg w = some q) (p : Phase) (v : Warp) :
    (s.move q p).current cfg v = if v = w then p else s.current cfg v := by
  change (s.ticket cfg v).elim Phase.idle ((s.move q p).phase) =
    if v = w then p else (s.ticket cfg v).elim Phase.idle s.phase
  by_cases own : v = w
  · subst v
    simp [focus]
  · cases hv : s.ticket cfg v with
    | none => simp [own]
    | some t =>
      have distinct : t ≠ q := by
        intro same
        subst t
        exact own (Config.work_unique hv focus).1
      simp [own, distinct]

private theorem work_moved {s : State} {cfg : Config} {w : Warp} {q : Nat} {p : Phase}
    (work : s.WorkSound cfg) (focus : s.ticket cfg w = some q) (live : p ≠ .done) :
    (s.move q p).WorkSound cfg := by
  refine ⟨work.bound, ?_, ?_, ?_⟩
  · intro v i t atI before
    change i < s.next v at before
    by_cases cut : t = q
    · subst t
      obtain ⟨rfl, rfl⟩ := Config.work_unique atI focus
      omega
    · simpa [cut] using work.past v i t atI before
  · intro v i t atI after
    change s.next v < i at after
    by_cases cut : t = q
    · subst t
      obtain ⟨rfl, rfl⟩ := Config.work_unique atI focus
      omega
    · simpa [cut] using work.future v i t atI after
  · intro v t atI
    by_cases cut : t = q
    · simpa [cut] using live
    · simpa [cut] using work.current v t atI

private theorem release_next (s : State) (w v : Warp) (q : Nat) :
    (s.release w q).next v = if v = w then s.next w + 1 else s.next v := rfl

private theorem release_work {s : State} {cfg : Config} {w : Warp} {q : Nat}
    (work : s.WorkSound cfg) (focus : s.ticket cfg w = some q) : (s.release w q).WorkSound cfg := by
  have same (v : Warp) (i : Nat) {t : Nat} (atI : (cfg.work v)[i]? = some t) (h : t = q) :
      v = w ∧ i = s.next w := Config.work_unique (h ▸ atI) focus
  have touched : s.next w < (cfg.work w).length := (List.getElem?_eq_some_iff.mp focus).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    rw [release_next]
    split
    next eq => subst v; omega
    next _ => exact work.bound v
  · intro v i t atI before
    change i < (s.release w q).next v at before
    change (s.move q .done).phase t = .done
    rw [release_next] at before
    rw [move_phase]
    by_cases sameTicket : t = q
    · simp [sameTicket]
    · rw [ite_eq_right sameTicket]
      apply work.past v i t atI
      by_cases own : v = w
      · subst v
        rw [ite_eq_left rfl] at before
        have differs : i ≠ s.next w := by
          intro eq
          subst i
          exact sameTicket (Option.some.inj (atI.symm.trans focus))
        omega
      · simpa [own] using before
  · intro v i t atI after
    change (s.move q .done).phase t = .idle
    change (s.release w q).next v < i at after
    rw [release_next] at after
    rw [move_phase]
    by_cases sameTicket : t = q
    · obtain ⟨rfl,rfl⟩ := same v i atI sameTicket
      rw [ite_eq_left rfl] at after
      omega
    · rw [ite_eq_right sameTicket]
      apply work.future v i t atI
      by_cases own : v = w
      · subst v; simp at after; omega
      · simpa [own] using after
  · intro v t atI
    change (cfg.work v)[(s.release w q).next v]? = some t at atI
    have tne : t ≠ q := by
      intro ht
      obtain ⟨rfl, atOld⟩ := same v _ atI ht
      simp [release_next] at atOld
    change (s.move q .done).phase t ≠ .done
    rw [move_phase, ite_eq_right tne]
    by_cases own : v = w
    · subst v
      simp [release_next] at atI
      rw [work.future w (s.next w + 1) t atI (by omega)]
      decide
    · rw [release_next, ite_eq_right own] at atI
      exact work.current v t atI

private theorem release_current {s : State} {cfg : Config} {w : Warp} {q : Nat}
    (work : s.WorkSound cfg) (focus : s.ticket cfg w = some q) (v : Warp) :
    (s.release w q).current cfg v = if v = w then .idle else s.current cfg v := by
  by_cases own : v = w
  · subst v
    simp only [current, ticket, release_next, eq_self, ite_true]
    cases next : (cfg.work w)[s.next w + 1]? with
    | none => rfl
    | some t =>
      have ne : t ≠ q := by
        intro h
        subst t
        have h := (Config.work_unique next focus).2
        omega
      change (s.move q .done).phase t = .idle
      rw [move_phase, ite_eq_right ne]
      exact work.future w _ t next (by omega)
  · rw [ite_eq_right own]
    have cursor : (s.release w q).ticket cfg v = s.ticket cfg v := by
      simp [ticket, release_next, own]
    simp only [current, cursor]
    cases h : s.ticket cfg v with
    | none => rfl
    | some t =>
      have ne : t ≠ q := by
        intro eq
        subst t
        exact own (Config.work_unique h focus).1
      change (s.move q .done).phase t = s.phase t
      simp [ne]

private theorem moved_lock {s : State} {cfg : Config} {head : Nat} {w : Warp} {q : Nat} {p : Phase}
    (hs : s.Sound cfg head) (focus : s.ticket cfg w = some q) (equal : p.holdsLock = (s.phase q).holdsLock) :
    ∀ v, ((s.move q p).current cfg v).holdsLock = true ↔ s.lock = some v := by
  intro v
  by_cases own : v = w
  · subst v
    rw [current_moved focus, ite_eq_left rfl, equal]
    simpa [current, focus] using hs.lockValid w
  · rw [current_moved focus, ite_eq_right own]
    exact hs.lockValid v

private theorem acquired_lock {s : State} {cfg : Config} {head : Nat} {w : Warp} {q : Nat}
    (hs : s.Sound cfg head) (focus : s.ticket cfg w = some q) (free : s.lock = none) :
    ∀ v, (({ s.move q .locked with lock := some w } : State).current cfg v).holdsLock = true ↔
      some w = some v := by
  intro v
  change ((s.move q .locked).current cfg v).holdsLock = true ↔ _
  rw [current_moved focus]
  by_cases same : v = w
  · simp [same, Phase.holdsLock]
  · simp only [same, ite_false, hs.lockValid v, Option.some.injEq]
    simp [free, Ne.symm same]

private theorem released_lock {s : State} {cfg : Config} {head : Nat} {w : Warp} {q : Nat}
    (hs : s.Sound cfg head) (focus : s.ticket cfg w = some q) (locked : (s.phase q).holdsLock = true) :
    ∀ v, ((s.release w q).current cfg v).holdsLock = true ↔ none = some v := by
  have owner : s.lock = some w := (hs.lockValid w).mp (by simp [current, focus, locked])
  intro v
  rw [release_current hs.work focus]
  by_cases same : v = w
  · simp [same, Phase.holdsLock]
  · simp [same, hs.lockValid v, owner, Ne.symm same]

private theorem moved_score {s : State} {cfg : Config} {head q : Nat} {p : Phase}
    (hs : s.Sound cfg head) (same : p.isReported = (s.phase q).isReported) :
    ∀ r, s.board.covers r ↔ ((s.move q p).phase r).isReported = true := by
  intro r
  rw [move_phase]
  by_cases hij : r = q
  · subst r
    simp [same, hs.scoreboard q]
  · rw [ite_eq_right hij, hs.scoreboard r]

private theorem reported_score {s : State} {cfg : Config} {head q : Nat} {board : DeepEPSenderWindow.Window}
    (hs : s.Sound cfg head)
    (edge : DeepEPSenderWindow.report 32 s.board q = some board) :
    ∀ r, board.covers r ↔ ((s.move q .reported).phase r).isReported = true := by
  intro r
  rw [DeepEPSenderWindow.report_covers_exactly edge, move_phase]
  by_cases same : r = q
  · simp [same, Phase.isReported]
  · simp [same, hs.scoreboard r]

private theorem board_grows {width : Nat} {current next : DeepEPSenderWindow.Window} {q : Nat}
    (step : DeepEPSenderWindow.report width current q = some next) : current.ready ≤ next.ready := by
  have drain_middle (fuel : Nat) (w : DeepEPSenderWindow.Window) :
      w.ready ≤ (DeepEPSenderWindow.drain fuel w).ready := by
    induction fuel generalizing w with
    | zero => exact Nat.le_refl _
    | succ old ih =>
      simp only [DeepEPSenderWindow.drain]
      split
      · exact Nat.le_trans (Nat.le_succ _) (ih w.shift)
      · exact Nat.le_refl _
  unfold DeepEPSenderWindow.report at step
  split at step
  · cases step
    exact drain_middle width (current.insert q)
  · simp at step

private theorem live_recent {s : State} {cfg : Config} {head q : Nat} {p : Phase}
    (hs : s.Sound cfg head) (bound : q < cfg.records.length ∧ q < head + cfg.capacity) :
    ∀ r, (s.move q p).phase r ≠ .idle → r < cfg.records.length ∧ r < head + cfg.capacity := by
  intro r used
  by_cases same : r = q
  · subst r
    exact bound
  · exact hs.recent r (by simpa [same] using used)

private theorem preserved_cells {s : State} {cfg : Config} {head q : Nat} {p : Phase}
    (hs : s.Sound cfg head) (oldUsed : s.phase q ≠ .idle)
    (sameFields : ∀ img, Cell.expected p img = Cell.expected (s.phase q) img) :
    ∀ r img, cfg.records[r]? = some img → head ≤ r → (s.move q p).phase r ≠ .idle →
      s.read cfg r = Cell.expected ((s.move q p).phase r) img := by
  intro r img known lo active
  by_cases same : r = q
  · subst r
    simpa [sameFields] using hs.bytes q img known lo oldUsed
  · simpa [same] using hs.bytes r img known lo (by simpa [same] using active)

private theorem writes_cells {s : State} {cfg : Config} {head q : Nat} {p : Phase} {img : Image}
    (hs : s.Sound cfg head) (positive : 0 < cfg.capacity) (focus : cfg.records[q]? = some img)
    (room : q < head + cfg.capacity) (lo : head ≤ q) :
    ∀ r value, cfg.records[r]? = some value → head ≤ r →
      (s.write cfg q p (Cell.expected p img)).phase r ≠ .idle →
      (s.write cfg q p (Cell.expected p img)).read cfg r =
        Cell.expected ((s.write cfg q p (Cell.expected p img)).phase r) value := by
  intro r value known live used
  have inside : q % cfg.capacity < s.slots.length := by
    rw [hs.slotCount]
    exact Nat.mod_lt _ positive
  by_cases same : r = q
  · subst r
    have valueEq : value = img := Option.some.inj (known.symm.trans focus)
    subst value
    simp [write, read, List.getD_eq_getElem?_getD, List.getElem?_set_self inside]
  · have oldUsed : s.phase r ≠ .idle := by simpa [write, same] using used
    have rb := (hs.recent r oldUsed).2
    have different : q % cfg.capacity ≠ r % cfg.capacity := by
      intro sameIndex
      by_cases older : r < q
      · have gone := CommVerify.Readers.previousAtSlot_lt_credit older sameIndex.symm
          (show q - head < cfg.capacity by omega)
        omega
      · have older' : q < r := by omega
        have gone := CommVerify.Readers.previousAtSlot_lt_credit older' sameIndex
          (show r - head < cfg.capacity by omega)
        omega
    simpa [write, read, List.getD_eq_getElem?_getD, List.getElem?_set_ne different, same] using
      hs.bytes r value known live oldUsed

private theorem complete_write {s : State} {cfg : Config} {head q : Nat} {p : Phase} {img : Image}
    {w : Warp} (hs : s.Sound cfg head) (focus : s.ticket cfg w = some q)
    (known : cfg.records[q]? = some img) (positive : 0 < cfg.capacity)
    (bound : q < head + cfg.capacity) (lo : head ≤ q) (live : p ≠ .done)
    (locks : p.holdsLock = (s.phase q).holdsLock)
    (scores : p.isReported = (s.phase q).isReported) :
    (s.write cfg q p (Cell.expected p img)).Sound cfg head := by
  exact ⟨work_moved hs.work focus live, moved_lock hs focus locks, moved_score hs scores,
    live_recent hs ⟨(List.getElem?_eq_some_iff.mp known).1,bound⟩, by simp [write, move, hs.slotCount],
    writes_cells hs positive known bound lo⟩

/-- The guard's signed Python offset is nonnegative on an actual unreported
ticket. In this short stream the finite-width retry stays disabled. -/
theorem report_bounds {s : State} {cfg : Config} {head q : Nat}
    (hs : s.Sound cfg head) (short : cfg.records.length < 32) (locked : s.phase q = .locked) :
    s.board.ready ≤ q ∧ q - s.board.ready < 32 := by
  have lower : s.board.ready ≤ q := by
    by_cases below : q < s.board.ready
    · have already := (hs.scoreboard q).mp (.inl below)
      simp [locked, Phase.isReported] at already
    · omega
  have bound := (hs.recent q (by simp [locked])).1
  exact ⟨lower, by omega⟩

theorem step_sound {s t : State} {cfg : Config} {head : Nat} {w : Warp}
    (hs : s.Sound cfg head) (positive : 0 < cfg.capacity) (short : cfg.records.length < 32)
    (headReady : head ≤ s.board.ready) (edge : s.step cfg head .good w = some t) :
    t.Sound cfg head ∧ s.board.ready ≤ t.board.ready := by
  cases ht : s.ticket cfg w with
  | none => simp [step, ht] at edge
  | some q =>
    cases hi : cfg.records[q]? with
    | none => simp [step, ht, hi] at edge
    | some img =>
      cases ph : s.phase q with
      | idle =>
        simp [step, ht, hi, ph] at edge
        obtain ⟨guard, rfl⟩ := edge
        have lower := old_head_before_unreported (q := q) hs headReady (by simp [ph, Phase.isReported])
        have room : q < head + cfg.capacity := by omega
        have exactWrite : s.firstCell cfg .good q img = Cell.expected .first img := rfl
        refine ⟨?_, Nat.le_refl _⟩
        rw [exactWrite]
        exact complete_write hs ht hi positive room lower (by decide)
          (by simp [ph, Phase.holdsLock]) (by simp [ph, Phase.isReported])
      | first =>
        simp [step, ht, hi, ph] at edge
        subst t
        have lower := old_head_before_unreported (q := q) hs headReady (by simp [ph, Phase.isReported])
        have use : s.phase q ≠ .idle := by simp [ph]
        have read := hs.bytes q img hi lower use
        have exactWrite : s.secondCell cfg .good q img = Cell.expected .second img := by
          simp [secondCell, read, ph, Cell.expected]
        refine ⟨?_, Nat.le_refl _⟩
        rw [exactWrite]
        exact complete_write hs ht hi positive (hs.recent q use).2 lower (by decide)
          (by simp [ph, Phase.holdsLock]) (by simp [ph, Phase.isReported])
      | second =>
        simp [step, ht, hi, ph] at edge
        subst t
        have lower := old_head_before_unreported (q := q) hs headReady (by simp [ph, Phase.isReported])
        have use : s.phase q ≠ .idle := by simp [ph]
        have read := hs.bytes q img hi lower use
        have exactWrite : s.finalCell cfg .good q img = Cell.expected .packed img := by
          simp [finalCell, read, ph, Cell.expected]
        refine ⟨?_, Nat.le_refl _⟩
        rw [exactWrite]
        exact complete_write hs ht hi positive (hs.recent q use).2 lower (by decide)
          (by simp [ph, Phase.holdsLock]) (by simp [ph, Phase.isReported])
      | packed =>
        simp [step, ht, hi, ph] at edge
        obtain ⟨free, rfl⟩ := edge
        have use : s.phase q ≠ .idle := by simp [ph]
        exact ⟨⟨work_moved hs.work ht (by decide), acquired_lock hs ht free,
          moved_score hs (by simp [ph, Phase.isReported]), live_recent hs (hs.recent q use), hs.slotCount,
          preserved_cells hs use (by simp [ph, Cell.expected])⟩, Nat.le_refl _⟩
      | locked =>
        have bounds := report_bounds hs short ph
        have noRetry : ¬32 ≤ q - s.board.ready := by omega
        cases hreport : DeepEPSenderWindow.report 32 s.board q with
        | none => simp [step, ht, hi, ph, noRetry, hreport] at edge
        | some board =>
          simp [step, ht, hi, ph, noRetry, hreport] at edge
          subst t
          have use : s.phase q ≠ .idle := by simp [ph]
          exact ⟨⟨work_moved hs.work ht (by decide), moved_lock hs ht (by simp [ph, Phase.holdsLock]),
            reported_score hs hreport, live_recent hs (hs.recent q use), hs.slotCount,
            preserved_cells hs use (by simp [ph, Cell.expected])⟩, board_grows hreport⟩
      | reported =>
        simp [step, ht, hi, ph] at edge
        subst t
        have use : s.phase q ≠ .idle := by simp [ph]
        exact ⟨⟨release_work hs.work ht, released_lock hs ht (by simp [ph, Phase.holdsLock]),
          moved_score hs (by simp [ph, Phase.isReported]), live_recent hs (hs.recent q use), hs.slotCount,
          preserved_cells hs use (by simp [ph, Cell.expected])⟩, Nat.le_refl _⟩
      | done => simp [step, ht, hi, ph] at edge

theorem board_width {s : State} {cfg : Config} {head i : Nat}
    (hs : s.Sound cfg head) (short : cfg.records.length < 32) (outside : 32 ≤ i) :
    s.board.bits.testBit i = false := by
  cases bit : s.board.bits.testBit i
  · rfl
  · have set : s.board.covers (s.board.ready + i) := by
      apply Or.inr
      simpa using bit
    have done := (hs.scoreboard _).mp set
    have nonzero : s.phase (s.board.ready + i) ≠ .idle := by
      intro empty
      simp [empty, Phase.isReported] at done
    have inside := (hs.recent _ nonzero).1
    omega

theorem short_report_drains {s : State} {cfg : Config} {head ticket : Nat} {next : DeepEPSenderWindow.Window}
    (hs : s.Sound cfg head) (short : cfg.records.length < 32)
    (edge : DeepEPSenderWindow.report 32 s.board ticket = some next) (valid : ticket < cfg.records.length) :
    next.bits.testBit 0 = false ∧ next.ready - s.board.ready < 32 := by
  refine ⟨DeepEPSenderWindow.report_ends_at_hole (fun i hi => board_width hs short hi) edge, ?_⟩
  apply DeepEPSenderWindow.shift_count_lt_word_of_short_stream short edge _ valid
  intro q covered
  have full := (hs.scoreboard q).mp covered
  exact (hs.recent q (by intro empty; simp [empty, Phase.isReported] at full)).1

theorem capture_available {s : State} {cfg : Config} {rdma : RDMADelivery.State} {transport : RDMADelivery.Config}
    (hs : s.Sound cfg rdma.head) (delivery : rdma.Sound transport) (seen : rdma.observed ≤ s.board.ready)
    (sameRecords : transport.records = cfg.records) (sameCapacity : transport.capacity = cfg.capacity) :
    rdma.Available transport (.capture s.source) := by
  apply RDMADelivery.State.capture_from_packed (packed := s.Packed) delivery
  · intro q lo
    exact packed_through_ready hs q (by omega)
  · intro q full live
    rw [sameRecords, sameCapacity]
    exact packed_slot hs full live

#assert_proof_axioms step_sound
#assert_proof_axioms capture_available
#assert_proof_axioms short_report_drains
#assert_proof_axioms available_ready
#assert_proof_axioms packed_cell
#assert_proof_axioms packed_slot
end State
end JointSender
