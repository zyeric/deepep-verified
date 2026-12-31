import JointCredit

namespace JointReceiver.RDMADelivery

open CommVerify.Readers

/-- Only the canonical sender's ordered transport counters and actual RDMA
destination slots. Warp ownership and the ready scoreboard remain upstream. -/
structure State where
  head : Nat := 0
  observed : Nat := 0
  issued : Nat := 0
  captured : List (Option Image) := []
  visible : Nat := 0
  published : Nat := 0
  cells : List (Option Image) := []
  deriving Repr, DecidableEq

structure Config where
  records : List Image
  capacity : Nat
  chunk : Nat

inductive Actor where
  | acquire (ready : Nat)
  | issue
  | capture (source : List (Option Image))
  | visible
  | publish
  | advanceHead (head : Nat)
  | stutter
  deriving Repr, DecidableEq

def atSlot (cells : List (Option Image)) (capacity ticket : Nat) : Option Image :=
  cells[ticket % capacity]?.getD none

/-- The canonical `visible` loop overwrites a contiguous slice by absolute
input ordinal. Each iteration writes just one physical RDMA slot. -/
def writeChunk (capacity : Nat) (cells : List (Option Image)) (start : Nat) :
    List (Option Image) → List (Option Image)
  | [] => cells
  | value :: rest => writeChunk capacity (cells.set (start % capacity) value) (start + 1) rest

theorem write_chunk_live {records : List Image} {capacity base start : Nat} {cells values : List (Option Image)}
    (positive : 0 < capacity) (size : cells.length = capacity)
    (before : base ≤ start) (span : start + values.length ≤ base + capacity)
    (prefixLive : ∀ q, base ≤ q → q < start → atSlot cells capacity q = records[q]?)
    (sameBytes : ∀ j, j < values.length → values[j]? = some (records[start + j]?)) :
    (writeChunk capacity cells start values).length = capacity ∧
      ∀ q, base ≤ q → q < start + values.length →
        atSlot (writeChunk capacity cells start values) capacity q = records[q]? := by
  induction values generalizing cells start with
  | nil => simpa [writeChunk] using And.intro size prefixLive
  | cons value rest ih =>
    have same : value = records[start]? := by
      have first := sameBytes 0 (by simp)
      simpa using first
    have bound : start % capacity < cells.length := by
      rw [size]
      exact Nat.mod_lt _ positive
    have newLive :
        ∀ q, base ≤ q → q < start + 1 →
          atSlot (cells.set (start % capacity) value) capacity q = records[q]? := by
      intro q lo hi
      by_cases target : q = start
      · subst q
        simp [atSlot, List.getElem?_set_self bound, same]
      · have earlier : q < start := by omega
        have differ : start % capacity ≠ q % capacity := by
          intro sameSlot
          have room : start - base < capacity := by simp at span; omega
          have lost := previousAtSlot_lt_credit earlier sameSlot.symm room
          omega
        have was := prefixLive q lo earlier
        simpa [atSlot, List.getElem?_set_ne differ] using was
    have equal : start + 1 + rest.length = start + (value :: rest).length := by simp; omega
    simp only [writeChunk, ← equal]
    refine ih (by simpa using size) (by omega) (by omega) newLive ?_
    intro j inside
    have next := sameBytes (j + 1) (by simp; omega)
    simpa [show start + (j + 1) = start + 1 + j by omega] using next

namespace State

def initial (cfg : Config) : State :=
  { cells := List.replicate cfg.capacity none }

def link (s : State) : LinkView :=
  ⟨s.head, s.published, s.cells⟩

def readIssue (s : State) (cfg : Config) (source : List (Option Image)) : List (Option Image) :=
  (List.range (s.issued - s.published)).map fun index =>
    atSlot source cfg.capacity (s.published + index)

def step (s : State) (cfg : Config) : Actor → Option State
  | .acquire ready =>
    if s.observed < ready then some { s with observed := ready } else none
  | .issue =>
    let ready := s.observed - s.issued
    if s.issued = s.published ∧ 0 < ready ∧ (cfg.chunk ≤ ready ∨ s.observed = cfg.records.length) then
      some { s with issued := s.issued + min ready cfg.chunk }
    else none
  | .capture source =>
    if s.published < s.issued ∧ s.captured = [] then
      some { s with captured := s.readIssue cfg source }
    else none
  | .visible =>
    if s.captured ≠ [] ∧ s.visible < s.issued then
      some { s with
        visible := s.issued
        cells := writeChunk cfg.capacity s.cells s.published s.captured }
    else none
  | .publish =>
    if s.published < s.issued ∧ s.visible = s.issued then
      some { s with published := s.issued, captured := [] }
    else none
  | .advanceHead head => some { s with head := head }
  | .stutter => some s

/-- Evidence passed by the sender or the shared coordinator before this
port can be used. The destination queue and receiver do not occur here.
The executable step handles the real source values independently. -/
def Available (s : State) (cfg : Config) : Actor → Prop
  | .acquire ready => ready ≤ cfg.records.length ∧ ready ≤ s.head + cfg.capacity
  | .capture source => ∀ q, s.published ≤ q → q < s.issued →
    atSlot source cfg.capacity q = cfg.records[q]?
  | .advanceHead head => s.head ≤ head ∧ head ≤ s.published
  | _ => True

def Transition (cfg : Config) (s t : State) : Prop :=
  ∃ action, s.step cfg action = some t ∧ s.Available cfg action

structure Sound (s : State) (cfg : Config) : Prop where
  bounds : s.head ≤ s.published ∧ s.published ≤ s.visible ∧ s.visible ≤ s.issued ∧
    s.issued ≤ s.observed ∧ s.observed ≤ cfg.records.length ∧ s.observed ≤ s.head + cfg.capacity
  phase : s.visible = s.published ∨ s.visible = s.issued
  staged : s.captured ≠ [] →
    s.captured.length = s.issued - s.published ∧
    ∀ j, j < s.captured.length → s.captured[j]? = some (cfg.records[s.published + j]?)
  cellLength : s.cells.length = cfg.capacity
  cellsLive : ∀ q, s.head ≤ q → q < s.visible →
    atSlot s.cells cfg.capacity q = cfg.records[q]?

/-- Span falls out of contiguous ready and the sender's packing credit.
No ordering between successful warp reports is needed. -/
theorem ready_bound {ready currentHead capacity limit : Nat} {packed : Nat → Prop}
    (readyPrefix : ∀ q, q < ready → packed q)
    (packWindow : ∀ q, packed q → q < currentHead + capacity)
    (packRange : ∀ q, packed q → q < limit) :
    ready ≤ limit ∧ ready ≤ currentHead + capacity := by
  by_cases empty : ready = 0
  · simp [empty]
  · have last := readyPrefix (ready - 1) (by omega)
    have a := packWindow (ready - 1) last
    have b := packRange (ready - 1) last
    omega

/-- These are the two sender facts needed at an actual capture: the
observed ready prefix is packed, and packed source slots at or past head
still contain the same record. The transport provides the numeric issue
bounds from its own transitions. -/
theorem capture_from_packed {s : State} {cfg : Config} {source : List (Option Image)}
    {packed : Nat → Prop} (hs : s.Sound cfg)
    (packed_prefix : ∀ q, q < s.observed → packed q)
    (source_lifetime : ∀ q, packed q → s.head ≤ q →
      atSlot source cfg.capacity q = cfg.records[q]?) :
    s.Available cfg (.capture source) := by
  intro q lo hi
  obtain ⟨head, pub, visible, issue, _, _⟩ := hs.bounds
  exact source_lifetime q (packed_prefix q (Nat.lt_of_lt_of_le hi issue)) (Nat.le_trans head lo)

theorem initial_sound (cfg : Config) : (initial cfg).Sound cfg := by
  constructor <;> simp [initial]

theorem view_live {s : State} {cfg : Config} (hs : s.Sound cfg) :
    s.published ≤ cfg.records.length ∧
    ∀ q, s.head ≤ q → q < s.published → s.link.value cfg.capacity q = cfg.records[q]? := by
  obtain ⟨a,b,c,d,e,f⟩ := hs.bounds
  refine ⟨by omega, fun q lo hi => ?_⟩
  exact hs.cellsLive q lo (by omega)

theorem step_sound {s t : State} {cfg : Config} {action : Actor}
    (positive : 0 < cfg.capacity) (hs : s.Sound cfg)
    (given : s.Available cfg action) (edge : s.step cfg action = some t) :
    t.Sound cfg ∧ s.published ≤ t.published ∧ s.head ≤ t.head := by
  have ⟨a,b,c,d,e,f⟩ := hs.bounds
  cases action with
  | acquire ready =>
    simp only [step] at edge
    split at edge
    next larger =>
      cases edge
      obtain ⟨readyEnd, readyRoom⟩ := given
      exact ⟨{ hs with bounds := ⟨a,b,c,by change s.issued ≤ ready; omega,readyEnd,readyRoom⟩ }, Nat.le_refl _, Nat.le_refl _⟩
    next _ => simp at edge
  | issue =>
    simp only [step] at edge
    split at edge
    next canIssue =>
      cases edge
      have inst := canIssue.1
      have noPrior : s.captured = [] := by
        by_cases empty : s.captured = []
        · exact empty
        · have size := (hs.staged empty).1
          exact False.elim (by
            have nonzero : 0 < s.captured.length := List.length_pos_iff.mpr empty
            omega)
      have stays : s.visible = s.published := by omega
      refine ⟨{ hs with bounds := ⟨a,b,?_,?_,e,f⟩, phase := Or.inl stays, staged := ?_ },
        Nat.le_refl _, Nat.le_refl _⟩
      · change s.visible ≤ s.issued + min (s.observed - s.issued) cfg.chunk
        omega
      · change s.issued + min (s.observed - s.issued) cfg.chunk ≤ s.observed
        omega
      · simp [noPrior]
    next _ => simp at edge
  | capture source =>
    simp only [step] at edge
    split at edge
    next capturing =>
      cases edge
      refine ⟨{ hs with staged := ?_ }, Nat.le_refl _, Nat.le_refl _⟩
      intro _
      simp only [readIssue, List.length_map, List.length_range]
      refine ⟨trivial, fun j inside => ?_⟩
      have idx : (List.range (s.issued - s.published))[j]? = some j := by
        simp [inside]
      simp only [List.getElem?_map, idx, Option.map_some]
      rw [given (s.published + j) (by omega) (by omega)]
    next _ => simp at edge
  | visible =>
    simp only [step] at edge
    split at edge
    next write =>
      cases edge
      have stage := hs.staged write.1
      have start : s.visible = s.published := hs.phase.resolve_right (by omega)
      have newBound : s.published + s.captured.length ≤ s.head + cfg.capacity := by
        rw [stage.1]
        omega
      have stored := write_chunk_live positive hs.cellLength a newBound
        (fun q lo hi => hs.cellsLive q lo (by omega)) stage.2
      exact ⟨{ hs with
        bounds := ⟨a,by change s.published ≤ s.issued; omega,Nat.le_refl _,d,e,f⟩
        phase := Or.inr rfl
        cellLength := stored.1
        cellsLive := fun q lo hi => stored.2 q lo (by
          change q < s.issued at hi
          rw [stage.1]; omega) }, Nat.le_refl _, Nat.le_refl _⟩
    next _ => simp at edge
  | publish =>
    simp only [step] at edge
    split at edge
    next ready =>
      cases edge
      exact ⟨{ hs with
        bounds := ⟨by change s.head ≤ s.issued; omega, by change s.issued ≤ s.visible; omega,c,d,e,f⟩
        phase := Or.inr ready.2
        staged := by simp }, Nat.le_of_lt ready.1, Nat.le_refl _⟩
    next _ => simp at edge
  | advanceHead head =>
    cases edge
    obtain ⟨later, upto⟩ := given
    exact ⟨{ hs with
      bounds := ⟨upto,b,c,d,e,by change s.observed ≤ head + cfg.capacity; omega⟩
      cellsLive := fun q low hi => hs.cellsLive q (Nat.le_trans later low) hi },
      Nat.le_refl _, later⟩
  | stutter =>
    cases edge
    exact ⟨hs, Nat.le_refl _, Nat.le_refl _⟩

theorem reachable_sound {s : State} {cfg : Config} (positive : 0 < cfg.capacity)
    (reached : CommVerify.Reachable (Transition cfg) (initial cfg) s) : s.Sound cfg := by
  apply reached.invariant (initial_sound cfg)
  rintro a b ⟨action, edge, given⟩ hs
  exact (step_sound positive hs given edge).1

#assert_proof_axioms write_chunk_live
#assert_proof_axioms ready_bound
#assert_proof_axioms capture_from_packed
#assert_proof_axioms reachable_sound
end State
end JointReceiver.RDMADelivery
