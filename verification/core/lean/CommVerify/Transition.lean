namespace CommVerify

/-- A finite execution of the supplied transition relation, starting at `start`. -/
inductive Reachable {State : Type u} (step : State → State → Prop) (start : State) :
    State → Prop where
  | initial : Reachable step start start
  | step {before after} : Reachable step start before → step before after →
      Reachable step start after

theorem Reachable.invariant {State : Type u} {step : State → State → Prop}
    {start final : State} {inv : State → Prop} (h : Reachable step start final)
    (hInit : inv start) (hStep : ∀ {s t}, step s t → inv s → inv t) : inv final := by
  induction h with
  | initial => exact hInit
  | step _ hEdge ih => exact hStep hEdge ih

/-- Replay selects a concrete finite witness for the executable transitions. -/
def replay {Actor : Type u} {State : Type v} (tick : Actor → State → Option State) :
    List Actor → State → Option State
  | [], state => some state
  | actor :: rest, state => (tick actor state).bind (replay tick rest)

/-- The scheduling relation permits any actor whose tick can take a step. -/
abbrev Scheduled {Actor : Type u} {State : Type v} (tick : Actor → State → Option State)
    (before after : State) : Prop := ∃ actor, tick actor before = some after

theorem replay_reachable {Actor : Type u} {State : Type v} (tick : Actor → State → Option State)
    {start current final : State} {schedule : List Actor}
    (reached : Reachable (Scheduled tick) start current)
    (executed : replay tick schedule current = some final) :
    Reachable (Scheduled tick) start final := by
  induction schedule generalizing current with
  | nil =>
    have h : current = final := by simpa [replay] using executed
    exact h ▸ reached
  | cons actor rest ih =>
    cases h : tick actor current with
    | none => simp [replay, h] at executed
    | some next =>
      exact ih (reached.step ⟨actor, h⟩) (by simpa [replay, h] using executed)

end CommVerify
