import ReceiverPlacement
import CommVerify.Readers

namespace JointReceiver

structure Inputs where
  sourceZero : List Image
  sourceOne : List Image
  reader : Nat
  rdmaCapacity : Nat
  peerCapacity : Nat
  deriving Repr, DecidableEq

namespace Inputs
def stream (cfg : Inputs) (source : Fin 2) : List Image :=
  if source = 0 then cfg.sourceZero else cfg.sourceOne

def keep (cfg : Inputs) (img : Image) : Bool :=
  img.mask.testBit cfg.reader

def wanted (cfg : Inputs) (source : Fin 2) : List Image :=
  (cfg.stream source).filter cfg.keep

def total (cfg : Inputs) : Nat :=
  (orderedOutput cfg.wanted).length

def WellFormed (cfg : Inputs) : Prop :=
  0 < cfg.rdmaCapacity ∧ 0 < cfg.peerCapacity ∧
    ∀ (src : Fin 2) (i : Nat) (img : Image), (cfg.stream src)[i]? = some img →
      img.source = src ∧ img.ordinal = i
end Inputs

structure LinkView where
  head : Nat := 0
  published : Nat := 0
  cells : List (Option Image) := []
  deriving Repr, DecidableEq

namespace LinkView
def value (link : LinkView) (capacity ordinal : Nat) : Option Image :=
  link.cells[ordinal % capacity]?.getD none

/-- Sender/transport boundary, independent of selection, receiver placement,
and NVL completion. The actual cell is valid on the published live interval. -/
def Live (link : LinkView) (cfg : Inputs) (src : Fin 2) : Prop :=
  link.published ≤ (cfg.stream src).length ∧
    ∀ i, link.head ≤ i → i < link.published →
      link.value cfg.rdmaCapacity i = (cfg.stream src)[i]?
end LinkView

structure Landing where
  fromZero : LinkView := {}
  fromOne : LinkView := {}
  deriving Repr, DecidableEq

namespace Landing
def link (landing : Landing) (src : Fin 2) : LinkView :=
  if src = 0 then landing.fromZero else landing.fromOne

def initial (cfg : Inputs) : Landing :=
  let link : LinkView := { cells := List.replicate cfg.rdmaCapacity none }
  ⟨link, link⟩

theorem initial_live (cfg : Inputs) (src : Fin 2) : ((initial cfg).link src).Live cfg src := by
  rcases source_cases src with rfl | rfl <;> simp [LinkView.Live, initial, link]
end Landing

structure Selector where
  cursors : Lanes := (0, 0)
  poll : Fin 2 := 0
  active : Option (Fin 2) := none
  pending : Bool := false
  records : List Image := []
  deriving Repr, DecidableEq

inductive SelectOp where
  | poll (room : Bool)
  | skip
  | issue
  | observe
  deriving Repr, DecidableEq

namespace Selector

def activeCell (s : Selector) (cfg : Inputs) (landing : Landing) (src : Fin 2) :
    Option Image :=
  (landing.link src).value cfg.rdmaCapacity (s.cursors.get src)

def step (s : Selector) (cfg : Inputs) (landing : Landing) : SelectOp → Option Selector
  | .poll room =>
      if s.active.isNone ∧
          (s.cursors.get 0 ≠ (cfg.stream 0).length ∨ s.cursors.get 1 ≠ (cfg.stream 1).length) ∧
          room then
        let src := s.poll + 1
        some { s with
          poll := src
          active := if s.cursors.get src < (landing.link src).published then some src else none }
      else none
  | .skip => do
      let src ← s.active
      let cell ← s.activeCell cfg landing src
      if !s.pending && !cfg.keep cell then
        return { s with cursors := s.cursors.set src (s.cursors.get src + 1), active := none }
      else none
  | .issue => do
      let src ← s.active
      let cell ← s.activeCell cfg landing src
      let image ← (cfg.stream src)[s.cursors.get src]?
      if !s.pending && cfg.keep cell then
        return { s with pending := true, records := s.records ++ [image] }
      else none
  | .observe => do
      let src ← s.active
      if s.pending then
        return { s with
          cursors := s.cursors.set src (s.cursors.get src + 1)
          active := none
          pending := false }
      else none

/-- Canonical appends `f.records` at issue and advances the corresponding
input cursor at pull observation. Count the selected in-flight input once. -/
def scanned (s : Selector) (src : Fin 2) : Nat :=
  s.cursors.get src + if s.pending = true ∧ s.active = some src then 1 else 0

structure Sound (s : Selector) (cfg : Inputs) (landing : Landing) : Prop where
  inRange : ∀ src, s.scanned src ≤ (cfg.stream src).length
  bySource : ∀ src, fromSource src s.records =
    ((cfg.stream src).take (s.scanned src)).filter cfg.keep
  cursorPublished : ∀ src, s.cursors.get src ≤ (landing.link src).published
  activeBelow : ∀ src, s.active = some src → s.cursors.get src < (landing.link src).published
  busyActive : s.pending = true → s.active.isSome
  pendingImage : ∀ src, s.pending = true → s.active = some src →
    s.records.getLast? = (cfg.stream src)[s.cursors.get src]?

/-- Independent input guarantees. In particular credit cannot release the
RDMA generation while this forwarder still has its cursor on the input. -/
structure Provider (s : Selector) (cfg : Inputs) (landing : Landing) : Prop where
  live : ∀ src, (landing.link src).Live cfg src
  head : ∀ src, (landing.link src).head ≤ s.cursors.get src

theorem initial_sound (cfg : Inputs) : Sound {} cfg (Landing.initial cfg) := by
  constructor <;> simp [scanned, fromSource, Lanes.get]

theorem initial_provider (cfg : Inputs) : Provider {} cfg (Landing.initial cfg) := by
  exact ⟨Landing.initial_live cfg, fun src => by
    simp [Landing.initial, Landing.link, Lanes.get]⟩

theorem sources_prefix {s : Selector} {cfg : Inputs} {landing : Landing}
    (hs : s.Sound cfg landing) : SourcesPrefix s.records cfg.wanted := by
  intro src
  rw [hs.bySource]
  exact (List.take_prefix _ _).filter _

theorem refresh {s : Selector} {cfg : Inputs} {old new : Landing}
    (hs : s.Sound cfg old) (mono : ∀ src, (old.link src).published ≤ (new.link src).published) :
    s.Sound cfg new :=
  { hs with
    cursorPublished := fun src => Nat.le_trans (hs.cursorPublished src) (mono src)
    activeBelow := fun src h => Nat.lt_of_lt_of_le (hs.activeBelow src h) (mono src) }

theorem live_active {s : Selector} {cfg : Inputs} {landing : Landing} {src : Fin 2}
    (hs : s.Sound cfg landing) (provider : s.Provider cfg landing) (h : s.active = some src) :
    s.activeCell cfg landing src = (cfg.stream src)[s.cursors.get src]? :=
  (provider.live src).2 _ (provider.head src) (hs.activeBelow src h)

private theorem consumed {cfg : Inputs} {src : Fin 2} {i : Nat} {img : Image}
    (known : (cfg.stream src)[i]? = some img) :
    ((cfg.stream src).take (i+1)).filter cfg.keep =
      ((cfg.stream src).take i).filter cfg.keep ++ ([img].filter cfg.keep) := by
  simp [List.take_add_one, known]

private theorem skip_sound {s : Selector} {cfg : Inputs} {landing : Landing} {src : Fin 2} {img : Image}
    (hs : s.Sound cfg landing) (provider : s.Provider cfg landing)
    (active : s.active = some src) (idle : s.pending = false)
    (cell : s.activeCell cfg landing src = some img) (skip : cfg.keep img = false) :
    ({ s with cursors := s.cursors.set src (s.cursors.get src + 1), active := none } : Selector).Sound cfg landing := by
  have imgAt := (live_active hs provider active).symm.trans cell
  have inside := (List.getElem?_eq_some_iff.mp imgAt).1
  refine ⟨?_, ?_, ?_, by simp, by simp [idle], by simp [idle]⟩
  · intro other
    by_cases same : other = src
    · subst other
      simpa [scanned] using Nat.succ_le_of_lt inside
    · simpa [scanned, idle, same] using hs.inRange other
  · intro other
    by_cases same : other = src
    · subst other
      simpa [scanned, idle, consumed imgAt, skip] using hs.bySource src
    · simpa [scanned, idle, same] using hs.bySource other
  · intro other
    by_cases same : other = src
    · subst other
      simpa using Nat.succ_le_of_lt (hs.activeBelow src active)
    · simpa [same] using hs.cursorPublished other

private theorem issue_sound {s : Selector} {cfg : Inputs} {landing : Landing} {src : Fin 2} {img : Image}
    (hs : s.Sound cfg landing) (well : cfg.WellFormed)
    (active : s.active = some src) (idle : s.pending = false)
    (imgAt : (cfg.stream src)[s.cursors.get src]? = some img) (keep : cfg.keep img = true) :
    ({ s with pending := true, records := s.records ++ [img] } : Selector).Sound cfg landing := by
  have inside := (List.getElem?_eq_some_iff.mp imgAt).1
  have tag := (well.2.2 src _ img imgAt).1
  refine ⟨?_, ?_, hs.cursorPublished, hs.activeBelow, by simp [active], ?_⟩
  · intro other
    by_cases same : other = src
    · subst other
      simpa [scanned, active] using Nat.succ_le_of_lt inside
    · simpa [scanned, active, Ne.symm same, idle] using hs.inRange other
  · intro other
    by_cases same : other = src
    · subst other
      simpa [scanned, fromSource, active, tag, consumed imgAt, idle, keep] using hs.bySource src
    · simpa [scanned, fromSource, active, tag, Ne.symm same, idle] using hs.bySource other
  · intro other _ equal
    have eq : src = other := Option.some.inj (active.symm.trans equal)
    subst other
    simp [imgAt]

theorem step_sound {s t : Selector} {cfg : Inputs} {landing : Landing} {op : SelectOp}
    (hs : s.Sound cfg landing) (provider : s.Provider cfg landing) (well : cfg.WellFormed)
    (edge : s.step cfg landing op = some t) : t.Sound cfg landing := by
  cases op with
  | poll room =>
    simp only [step] at edge
    split at edge
    next enabled =>
      cases edge
      have noPending : s.pending = false := by
        cases hp : s.pending
        · rfl
        · have busy := hs.busyActive hp
          cases ha : s.active <;> simp [ha] at busy enabled
      refine ⟨?_, ?_, hs.cursorPublished, ?_, by simp [noPending], by simp [noPending]⟩
      · intro src; simpa [scanned, noPending] using hs.inRange src
      · intro src; simpa [scanned, noPending] using hs.bySource src
      · intro src atActive
        simp only at atActive
        split at atActive
        next lands => cases atActive; exact lands
        next _ => simp at atActive
    next _ => simp at edge
  | skip =>
    cases ha : s.active with
    | none => simp [step, ha] at edge
    | some src =>
      cases hc : s.activeCell cfg landing src with
      | none => simp [step, ha, hc] at edge
      | some img =>
        simp [step, ha, hc] at edge
        obtain ⟨⟨idle, skips⟩, rfl⟩ := edge
        exact skip_sound hs provider ha idle hc skips
  | issue =>
    cases ha : s.active with
    | none => simp [step, ha] at edge
    | some src =>
      cases hc : s.activeCell cfg landing src with
      | none => simp [step, ha, hc] at edge
      | some cell =>
        have imgAt := (live_active hs provider ha).symm.trans hc
        simp [step, ha, hc, imgAt] at edge
        obtain ⟨⟨idle, keeps⟩, rfl⟩ := edge
        simpa [ha] using issue_sound hs well ha idle imgAt keeps
  | observe =>
    cases ha : s.active with
    | none => simp [step, ha] at edge
    | some src =>
      simp only [step, ha] at edge
      split at edge
      next pending =>
        cases edge
        have equal : ∀ other,
            ({ s with
               cursors := s.cursors.set src (s.cursors.get src + 1)
               active := none
               pending := false } : Selector).scanned other = s.scanned other := by
          intro other
          by_cases same : other = src
          · subst other; simp [scanned, ha, pending]
          · simp [scanned, ha, pending, same, Ne.symm same]
        refine ⟨fun other => equal other ▸ hs.inRange other,
          fun other => equal other ▸ hs.bySource other, ?_, by simp, by simp, by simp⟩
        intro other
        by_cases same : other = src
        · subst other
          simpa using Nat.succ_le_of_lt (hs.activeBelow src ha)
        · simpa [same] using hs.cursorPublished other
      next _ => simp at edge

/-- The control update describes which field changes, kept separate from
the source-selection proof. `issue` and `observe` are paired with the
corresponding transition of the shared TMA counters in the caller. -/
def Effect (s t : Selector) (cfg : Inputs) : SelectOp → Prop
  | .poll _ => t = { s with poll := t.poll, active := t.active } ∧ s.active = none
  | .skip => ∃ src, s.active = some src ∧ s.pending = false ∧
      t = { s with cursors := s.cursors.set src (s.cursors.get src + 1), active := none }
  | .issue => ∃ src img, s.active = some src ∧ s.pending = false ∧
      (cfg.stream src)[s.cursors.get src]? = some img ∧
      t = { s with pending := true, records := s.records ++ [img] }
  | .observe => ∃ src, s.active = some src ∧ s.pending = true ∧
      t = { s with
        cursors := s.cursors.set src (s.cursors.get src + 1)
        active := none
        pending := false }

theorem step_effect {s t : Selector} {cfg : Inputs} {landing : Landing} {op : SelectOp}
    (edge : s.step cfg landing op = some t) : s.Effect t cfg op := by
  cases op with
  | poll room =>
    simp only [step] at edge
    split at edge
    next guard =>
      cases edge
      change _ ∧ s.active = none
      exact ⟨rfl, by cases h : s.active <;> simp [h] at guard ⊢⟩
    next _ => simp at edge
  | observe =>
    cases ha : s.active with
    | none => simp [step, ha] at edge
    | some src =>
      simp [step, ha] at edge
      exact ⟨src, ha, edge.1, edge.2.symm⟩
  | skip =>
    cases ha : s.active with
    | none => simp [step, ha] at edge
    | some src =>
      cases hc : s.activeCell cfg landing src with
      | none => simp [step, ha, hc] at edge
      | some img =>
        simp [step, ha, hc] at edge
        exact ⟨src, ha, edge.1.1, edge.2.symm⟩
  | issue =>
    cases ha : s.active with
    | none => simp [step, ha] at edge
    | some src =>
      cases hc : s.activeCell cfg landing src with
      | none => simp [step, ha, hc] at edge
      | some img =>
        cases hi : (cfg.stream src)[s.cursors.get src]? with
        | none => simp [step, ha, hc, hi] at edge
        | some known =>
          simp [step, ha, hc, hi] at edge
          exact ⟨src, known, ha, edge.1.1, hi, by rw [← edge.2, ha]⟩

theorem monotone {s t : Selector} {cfg : Inputs} {landing : Landing} {op : SelectOp}
    (edge : s.step cfg landing op = some t) : ∀ src, s.cursors.get src ≤ t.cursors.get src := by
  intro src
  have advanced (cur : Fin 2) : s.cursors.get src ≤
      (s.cursors.set cur (s.cursors.get cur + 1)).get src := by
    rw [Lanes.get_set]
    split
    next same => simp [same]
    next _ => exact Nat.le_refl _
  have effect := step_effect edge
  cases op
  · rw [effect.1]
    exact Nat.le_refl _
  · obtain ⟨cur, _, _, rfl⟩ := effect
    exact advanced cur
  · obtain ⟨_, _, _, _, _, rfl⟩ := effect
    exact Nat.le_refl _
  · obtain ⟨cur, _, _, rfl⟩ := effect
    exact advanced cur

#assert_proof_axioms sources_prefix
#assert_proof_axioms live_active
#assert_proof_axioms step_sound
#assert_proof_axioms monotone

end Selector
end JointReceiver
