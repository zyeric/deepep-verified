import ProgressStable

namespace Q1.Progress
open N9.ForwarderBatch
open N9.CoordinatorWindow (selected decided hits routeConservation)

/-! Deterministic control instruction for one forwarder. Only the two
polling branches consult the environment. The wait branch will be
dispatched by a distinct copy-completion site. -/
namespace Forward

def waiting (x : State) : Bool :=
  match x.phase with
  | .waitCopy _ => true
  | _ => false

def poll (x : State) (tail : S → Nat) : Option Nat :=
  if 0 < x.remaining x.candidate ∧ x.rdmaHead x.candidate = x.rdmaTail x.candidate
  then some (tail x.candidate) else none

def step (cfg : Inputs) (x : State) (head : Nat) (tail : S → Nat) : State :=
  match x.phase with
  | .outer => if x.hasPending then {x with phase := .nvlRoom}
      else {x with phase := .retired, retiredBit := true}
  | .nvlRoom => if x.hasNvlRoom cfg then {x with phase := .poll} else {x with nvlHead := head}
  | .poll => x.polled (poll x tail)
  | .loop b => if b.ordinal < b.limit then x.inspected b else x.reported b
  | .route b => if cfg.routed b.source b.ordinal then x.selected cfg b
      else {x with phase := .loop b.next}
  | .waitCopy b => {x with phase := .loop b.next}
  | .publish => {x with phase := .outer,nvlPublished := x.nvlTail}
  | .retired => x

/-- Event carried by the existing N9 relation. There is no instruction
at a retired state. That case is excluded by the caller and by legal. -/
def action (cfg : Inputs) (x : State) (head : Nat) (tail : S → Nat) : Event :=
  match x.phase with
  | .outer => if x.hasPending then .enterOuterBody else .retire cfg.owner
  | .nvlRoom => if x.hasNvlRoom cfg then .hasNvlRoom else .readNvlHead head
  | .poll => .pollSource x.candidate (poll x tail)
  | .loop b => if b.ordinal < b.limit then
      .inspect b.source b.ordinal (b.ordinal % cfg.rdmaCapacity) (cfg.mask b.source b.ordinal)
    else .batchStore (cfg.owner.report b.source) b.limit
  | .route b => if cfg.routed b.source b.ordinal then
      .copyToNvl b.source b.ordinal (x.nvlTail % cfg.nvlCapacity) else .skip b.source b.ordinal
  | .waitCopy b => .fullWait b.source b.ordinal
  | .publish => .publishNvl x.nvlTail
  | .retired => .retire cfg.owner

variable {a : Input} {d : D} {r : R} {cfg : Inputs} {x y : State} {e : Event}

theorem legal {head : Nat} {tail : S → Nat} (live : x.phase ≠ .retired)
    (ack : head ≤ x.nvlPublished) (sample : ∀ s, x.rdmaTail s ≤ tail s ∧ tail s ≤ cfg.total s) :
    Step cfg x (action cfg x head tail) (step cfg x head tail) ∧
    (action cfg x head tail).nonRegressive x := by
  unfold step action
  cases phase : x.phase with
  | outer =>
    dsimp only
    split
    · exact ⟨.outer phase (by assumption),trivial⟩
    · exact ⟨.retire phase (by assumption),trivial⟩
  | nvlRoom =>
    dsimp only
    split
    · exact ⟨.room phase (by assumption),trivial⟩
    · rename_i no
      exact ⟨by simpa [phase] using Step.readNvlHead phase no ack,trivial⟩
  | poll =>
    dsimp only [poll]
    split
    · exact ⟨.poll phase ⟨by assumption,(sample _).2⟩,(sample _).1⟩
    · exact ⟨.poll phase (by assumption),trivial⟩
  | loop b =>
    dsimp only
    split
    · exact ⟨.inspect phase (by assumption),trivial⟩
    · exact ⟨.report phase (by assumption),trivial⟩
  | route b =>
    dsimp only
    split
    · exact ⟨.copy phase (by assumption),trivial⟩
    · exact ⟨.skip phase (Bool.eq_false_iff.mpr (by assumption)),trivial⟩
  | waitCopy b => exact ⟨.waited phase,trivial⟩
  | publish => exact ⟨.publish phase,trivial⟩
  | retired => contradiction

theorem monotone_acquires {frames : List Frame}
    (prefixRun : Run cfg x frames) (ordered : CoherentAcquires frames)
    (safe : e.nonRegressive x) (y : State) :
    CoherentAcquires (frames ++ [⟨x,e,y⟩]) := by
  intro s
  have earlier (v) (mem : v ∈ acquiredTails frames s) : v ≤ x.rdmaTail s := by
    rw [cached_tail_is_last_acquire prefixRun]
    have chain := ordered s
    cases last : (acquiredTails frames s).getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp last
      simp [empty] at mem
    | some n =>
      obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [eq] at mem chain
      rcases List.mem_append.mp mem with left | right
      · exact chain.rel_of_mem_append left (List.mem_singleton_self n)
      · exact Nat.le_of_eq (List.mem_singleton.mp right)
  rw [acquiredTails,List.filterMap_append]
  refine List.pairwise_append.mpr ⟨ordered s,?_,?_⟩
  · simp [List.filterMap_cons]; split <;> simp
  · intro v mem n last
    have le := earlier v mem
    cases e with
    | pollSource src sample =>
      cases sample with
      | none => simp [Event.acquiredTail] at last
      | some t =>
        by_cases same : src = s
        · subst src
          have eq : n = t := by simpa [Event.acquiredTail] using last
          subst n; exact Nat.le_trans le safe
        · simp [Event.acquiredTail,same] at last
    | enterOuterBody | readNvlHead | hasNvlRoom | inspect | skip | copyToNvl | fullWait
      | batchStore | publishNvl | retire => simp [Event.acquiredTail] at last

theorem cache_next (x : State) (head : Nat) (tail : S → Nat)
    (mono : ∀ s, x.rdmaTail s ≤ tail s) (s : S) :
    (step cfg x head tail).rdmaTail s ≤ tail s := by
  cases h : x.phase with
  | poll =>
    by_cases same : s = x.candidate
    · subst s
      simp [step,h,State.polled,poll,State.polledTail]
      split <;> simp [mono]
    · simpa [step,h,State.polled,same] using mono s
  | outer | nvlRoom | loop | route =>
    simp only [step,h]
    split <;> exact mono s
  | waitCopy | publish | retired => simpa [step,h] using mono s

theorem head_next {head : Nat} {tail : S → Nat} {ack : Nat}
    (prev : x.nvlHead ≤ ack) (sample : head ≤ ack) :
    (step cfg x head tail).nvlHead ≤ ack := by
  cases h : x.phase with
  | outer | nvlRoom | loop | route =>
    simp only [step,h]
    split <;> first | exact prev | exact sample
  | waitCopy | publish | poll | retired => simpa [step,h,State.polled] using prev

theorem reported (run : Reached cfg x) : x.reportValue = x.rdmaHead := by
  funext s
  simp only [State.reportValue,(reached_invariant run).stores]
  split
  · rename_i zero
    rw [zero]; rfl
  · rfl

theorem hits_mono (cfg : Inputs) (s : S) {m n : Nat} (h : m ≤ n) :
    hits cfg s m ≤ hits cfg s n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [hits]; omega

theorem tail_bound (run : Reached (a.cfg d r) x) : x.nvlTail ≤ a.rows d r := by
  have within (s) : decided x s ≤ a.total d s := by
    have inspected := inspected_prefix_bound (reached_invariant run) s
    rw [Input.size] at inspected
    cases phase : x.phase <;> simp [decided,State.inspectedPrefix,phase,setSource] at inspected ⊢ <;>
      first | exact inspected | (split <;> split at inspected <;> first | contradiction | omega)
  rw [routeConservation run]
  exact Nat.add_le_add (hits_mono _ _ (within 0)) (hits_mono _ _ (within 1))

theorem retired (run : Reached (a.cfg d r) x) (flag : x.retiredBit = true) :
    x.nvlPublished = a.rows d r ∧ ∀ s, x.rdmaHead s = a.total d s := by
  have phase := (reached_invariant run).retired.mp flag
  have heads : x.rdmaHead = a.total d := by
    funext s
    exact (retired_heads run (a.formed d r) phase s).trans (a.size d r s)
  have eq : x.nvlTail = x.nvlPublished := by
    simpa [phase] using (reached_nvl_bounds run (a.formed d r).2.1).2
  exact ⟨by rw [← eq,routeConservation run]; simp [decided,phase,heads,Input.rows],congrFun heads⟩

/-- Preserve the reservation through the report store. The prior
publish-phase bound alone only says the *used* count fits. -/
theorem pending (run : Reached (a.cfg d r) x) (phase : x.phase = .publish) :
    x.nvlPublished + 2 ≤ 4 + x.nvlHead ∧ x.nvlPublished ≤ x.nvlTail ∧
    x.nvlTail ≤ x.nvlPublished + 2 := by
  cases run with
  | initial => contradiction
  | @step u _ prior edge =>
    obtain ⟨event,edge⟩ := edge
    cases edge with
    | @report b atLoop _ =>
      have bounds := (reached_nvl_bounds prior (a.formed d r).2.1).2
      simp only [atLoop] at bounds
      obtain ⟨⟨tail,room⟩,sent,_⟩ := bounds
      change b.sent ≤ 2 at sent
      exact ⟨room,by change u.nvlPublished ≤ u.nvlTail; omega,
        by change u.nvlTail ≤ u.nvlPublished + 2; omega⟩
    | poll =>
      simp only [State.polled] at phase
      split at phase <;> contradiction
    | readNvlHead h _ _ => simp [h] at phase
    | outer | room | inspect | skip | copy | waited | publish | retire =>
      simp [State.inspected,State.selected] at phase

def sum (x : State) := x.rdmaHead 0 + x.rdmaHead 1

/-- A batch store, even a zero-hit store, advances a source. Between the
store and the release of the NVL tail, the posted-input sum lags. -/
theorem sealStep (run : Reached cfg x) (edge : Step cfg x e y) (posted : Nat)
    (prev : posted ≤ sum x) (openBatch : x.phase = .publish ↔ posted < sum x) :
    let newPosted := if x.phase = .publish then sum x else posted
    posted ≤ newPosted ∧ newPosted ≤ sum y ∧ (y.phase = .publish ↔ newPosted < sum y) := by
  cases edge with
  | @report b phase done =>
    have grow := (actual_batch_store run (Step.report phase done) b.source b.limit
      (by simp [Event.reportAt])).1
    have lt : sum x < sum (x.reported b) := by
      rcases two b.source with h | h <;> simp [sum,State.reported,h] at grow ⊢ <;> omega
    simp only [phase,reduceCtorEq,ite_false]
    exact ⟨Nat.le_refl _,Nat.le_trans prev (Nat.le_of_lt lt),iff_of_true rfl (by omega)⟩
  | publish phase => simp [phase,sum]; exact prev
  | poll phase _ =>
    simp [phase] at openBatch
    simp [phase,State.polled,sum] at *
    split <;> simp_all
  | outer phase _ | readNvlHead phase _ _ | room phase _ | inspect phase _
  | skip phase _ | copy phase _ | waited phase | retire phase _ =>
    simp [phase] at openBatch
    simp [phase,State.inspected,State.selected,sum] at *
    <;> omega

#assert_proof_axioms monotone_acquires
#assert_proof_axioms legal
#assert_proof_axioms tail_bound
#assert_proof_axioms retired
#assert_proof_axioms pending
#assert_proof_axioms sealStep
end Forward
end Q1.Progress
