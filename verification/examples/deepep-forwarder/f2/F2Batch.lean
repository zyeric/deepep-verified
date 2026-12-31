import ForwarderBatchReports

/-! Projection of one column of the two-source normal full-wait loop.
A local step has no knowledge of a future report, grant or exit. -/
namespace ForwardCredit
open N9.ForwarderBatch

inductive Phase where
  | idle | routed | pending
  deriving DecidableEq, Repr

/-- All positions are *absolute input ordinals* of one source. A routed
record has been inspected, a pending record has additionally issued a
copy. Neither contributes to the safe prefix yet. -/
structure View where
  reported : Nat
  safe : Nat
  phase : Phase
  retired : Bool
  deriving DecidableEq, Repr

def view (src : Source) (s : State) : View :=
  let base : View := ⟨s.rdmaHead src, s.rdmaHead src, .idle, s.retiredBit⟩
  match s.phase with
  | .loop b => if src = b.source then {base with safe := b.ordinal} else base
  | .route b => if src = b.source then {base with safe := b.ordinal, phase := .routed} else base
  | .waitCopy b => if src = b.source then {base with safe := b.ordinal, phase := .pending} else base
  | _ => base

def View.inspected (v : View) := v.safe + if v.phase = .idle then 0 else 1

def View.copied (v : View) := v.safe + if v.phase = .pending then 1 else 0

theorem initial_view (cfg : Inputs) (src : Source) :
    view src (initial cfg) = ⟨0,0,.idle,false⟩ := rfl

theorem fields (s : State) (src : Source) :
    (view src s).reported = s.rdmaHead src ∧ (view src s).retired = s.retiredBit ∧
    (view src s).inspected = s.inspectedPrefix src := by
  cases h : s.phase <;> simp [view, View.inspected, State.inspectedPrefix, h]
  all_goals split <;> simp

/-- The cache guards in the external environment are checked at the load,
not at the later inspection. Cached polls consume no new supply. -/
def Supplied (src : Source) (published : Nat) : Event → Prop
  | .pollSource col (some value) => col = src → value ≤ published
  | _ => True

def InWindow (src : Source) (published : Nat) (s : State) :=
  s.rdmaTail src ≤ published ∧ s.rdmaHead src ≤ published

theorem localBounds {cfg : Inputs} {s : State} {src : Source} {published : Nat}
    (run : Reached cfg s) (w : InWindow src published s) :
    (view src s).reported ≤ (view src s).safe ∧
    (view src s).safe ≤ (view src s).inspected ∧ (view src s).inspected ≤ published := by
  obtain ⟨tail,head⟩ := w
  have bounds := (reached_invariant run).bounds
  cases h : s.phase with
  | loop b | route b | waitCopy b =>
    simp only [State.batchBounds,h] at bounds
    by_cases same : src = b.source
    · subst src
      obtain ⟨lo,_,cursor,limit⟩ := bounds
      simp [view,h,View.inspected] <;> omega
    · simp [view,h,View.inspected,same,head]
  | _ => simp [view,h,View.inspected,head]

theorem window_step {cfg : Inputs} {s t : State} {src : Source} {published : Nat} {ev : Event}
    (run : Reached cfg s) (edge : Step cfg s ev t)
    (w : InWindow src published s) (load : Supplied src published ev) :
    InWindow src published t := by
  cases edge with
  | @poll sample _ _ =>
    refine ⟨?_,w.2⟩
    by_cases eq : src = s.candidate
    · subst src
      cases sample with
      | none => simpa [State.polled, State.polledTail] using w.1
      | some n => simpa [State.polled, State.polledTail] using (load rfl)
    · simpa [State.polled,eq] using w.1
  | @report b h _ =>
    have bd : BatchBounds s b 0 := by simpa [State.batchBounds,h] using (reached_invariant run).bounds
    refine ⟨w.1,?_⟩
    by_cases eq : src = b.source
    · subst src
      simpa [State.reported] using Nat.le_trans bd.fromTail w.1
    · simpa [State.reported,eq] using w.2
  | _ => exact w

/-- Derived changes only. A completed hit must cross the wait, a miss
must have a false mask. Separate store and retirement edges have distinct
guards. `same` is also used for progress on the other source. -/
inductive Change (cfg : Inputs) (src : Source) : View → Event → View → Prop
  | same {v e} : Change cfg src v e v
  | inspect {v} (phase : v.phase = .idle) :
      Change cfg src v (.inspect src v.safe (v.safe % cfg.rdmaCapacity) (cfg.mask src v.safe))
        {v with phase := .routed}
  | skip {v} (phase : v.phase = .routed) (off : cfg.routed src v.safe = false) :
      Change cfg src v (.skip src v.safe) {v with safe := v.safe+1, phase := .idle}
  | copy {v slot} (phase : v.phase = .routed) (on : cfg.routed src v.safe = true) :
      Change cfg src v (.copyToNvl src v.safe slot) {v with phase := .pending}
  | wait {v} (phase : v.phase = .pending) :
      Change cfg src v (.fullWait src v.safe) {v with safe := v.safe+1, phase := .idle}
  | report {v} (phase : v.phase = .idle) (active : v.retired = false) (grew : v.reported < v.safe) :
      Change cfg src v (.batchStore (cfg.owner.report src) v.safe) {v with reported := v.safe}
  | retire {v} (phase : v.phase = .idle) (active : v.retired = false)
      (last : v.reported = cfg.total src) :
      Change cfg src v (.retire cfg.owner) {v with retired := true}

theorem project {cfg : Inputs} {s t : State} {ev : Event}
    (well : cfg.wellFormed) (run : Reached cfg s) (edge : Step cfg s ev t) (src : Source) :
    Change cfg src (view src s) ev (view src t) := by
  have inv := reached_invariant run
  cases edge with
  | @poll sample h _ =>
    have eq : view src (s.polled sample) = view src s := by
      by_cases ready : s.pollReady sample
      · by_cases same : src = s.candidate
        · subst src
          simp [view,State.polled,h,ready]
        · simp [view,State.polled,h,ready,same]
      · simp [view,State.polled,h,ready]
    rw [eq]
    exact .same
  | @inspect b h _ =>
    by_cases same : src = b.source
    · subst src
      simp [view,State.inspected,h]
      exact .inspect rfl
    · simp [view,State.inspected,h,same]
      exact .same
  | @skip b h off =>
    by_cases same : src = b.source
    · subst src
      simp [view,Batch.next,h]
      exact .skip rfl off
    · simp [view,Batch.next,h,same]
      exact .same
  | @copy b h on =>
    by_cases same : src = b.source
    · subst src
      simp [view,State.selected,Batch.select,h]
      exact .copy rfl on
    · simp [view,State.selected,Batch.select,h,same]
      exact .same
  | @waited b h =>
    by_cases same : src = b.source
    · subst src
      simp [view,Batch.next,h]
      exact .wait rfl
    · simp [view,Batch.next,h,same]
      exact .same
  | @report b h endLoop =>
    by_cases same : src = b.source
    · subst src
      have bd : BatchBounds s b 0 := by simpa [State.batchBounds,h] using inv.bounds
      have endEq : b.ordinal = b.limit := Nat.le_antisymm bd.cursor (Nat.le_of_not_gt endLoop)
      have active : s.retiredBit = false := by
        apply Bool.eq_false_iff.mpr
        intro bit
        have := inv.retired.mp bit
        simp [h] at this
      simp [view,State.reported,h,endEq]
      exact .report rfl active bd.positive
    · simp [view,State.reported,h,same]
      exact .same
  | retire h ended =>
    have account := conservation run well src
    have none : s.remaining src ≤ 0 := Int.le_of_not_gt (fun pos => ended ⟨src,pos⟩)
    have last : s.rdmaHead src = cfg.total src := by
      simp [State.inspectedPrefix,h] at account
      omega
    have active : s.retiredBit = false := by
      apply Bool.eq_false_iff.mpr
      intro bit
      have := inv.retired.mp bit
      simp [h] at this
    simp [view,h]
    exact .retire rfl active last
  | outer h _ | room h _ | publish h =>
    simp [view,h]
    exact .same
  | readNvlHead h _ _ =>
    simp [view,h]
    exact .same

#assert_proof_axioms project
#assert_proof_axioms window_step
#assert_proof_axioms localBounds
end ForwardCredit
