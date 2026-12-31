import CommVerify.Readers
import CommVerify.Transition
import CommVerify.ProofAudit

namespace CommVerify.Readers.Reuse

/-- A chronological trace retains the action and both states of every
transition. These occurrences remain distinguishable when values repeat. -/
structure Frame (State : Type u) (Actor : Type v) where
  before : State
  action : Actor
  after : State

inductive Trace {State : Type u} {Actor : Type v} (step : State → Actor → State → Prop)
    (initial : State) : State → List (Frame State Actor) → Prop where
  | initial : Trace step initial initial []
  | append {s t frames action} :
      Trace step initial s frames → step s action t →
      Trace step initial t (frames ++ [⟨s, action, t⟩])

namespace Trace

variable {State : Type u} {Actor : Type v} {initial s : State} {frames : List (Frame State Actor)}

theorem reachable {step : State → Actor → State → Prop} (h : Trace step initial s frames) :
    Reachable (fun a b => ∃ op, step a op b) initial s := by
  induction h with
  | initial => exact .initial
  | append _ edge ih => exact ih.step ⟨_, edge⟩

/-- The state before the indexed occurrence is reached by the preceding
part of this exact run. -/
theorem before_at {step : State → Actor → State → Prop} (run : Trace step initial s frames)
    (i : Fin frames.length) :
    Trace step initial (frames.get i).before (frames.take i.val) := by
  induction run with
  | initial => exact Fin.elim0 i
  | @append before after history action prior edge ih =>
    by_cases earlier : i.val < history.length
    · simpa [List.get_eq_getElem, List.getElem_append_left earlier,
        List.take_append_of_le_length (Nat.le_of_lt earlier)] using ih ⟨i.val, earlier⟩
    · have bound := i.isLt
      simp at bound
      have index : i.val = history.length := by omega
      simpa [List.get_eq_getElem, index, List.take_left] using prior

/-- Inspect the actual transition at an index of a well-formed run. -/
theorem edge_at {step : State → Actor → State → Prop} (run : Trace step initial s frames)
    (i : Fin frames.length) :
    step (frames.get i).before (frames.get i).action (frames.get i).after := by
  induction run with
  | initial => exact Fin.elim0 i
  | @append before after history action prior edge ih =>
    by_cases earlier : i.val < history.length
    · simpa [List.get_eq_getElem, List.getElem_append_left earlier] using ih ⟨i.val, earlier⟩
    · have bound := i.isLt
      simp at bound
      have index : i.val = history.length := by omega
      simpa [List.get_eq_getElem, index] using edge

/-- Lift the existing executable replay into the labeled relation used by
the proof. The returned frames have exactly the input action sequence. -/
theorem of_replay (tick : Actor → State → Option State)
    {actions : List Actor} {t : State}
    (prior : Trace (fun a op b => tick op a = some b) initial s frames)
    (played : replay tick actions s = some t) :
    ∃ all, Trace (fun a op b => tick op a = some b) initial t all ∧
      all.map Frame.action = frames.map Frame.action ++ actions := by
  induction actions generalizing s frames with
  | nil =>
    simp [replay] at played
    subst t
    exact ⟨_, prior, by simp⟩
  | cons op rest ih =>
    cases edge : tick op s with
    | none => simp [replay, edge] at played
    | some next =>
      obtain ⟨all, logged, actions⟩ := ih (prior.append edge) (by simpa [replay, edge] using played)
      exact ⟨all, logged, by simpa [List.append_assoc] using actions⟩

end Trace

/-- Each consumer declares actual dynamic endpoints and which input needs
them. A frontier is an exclusive bound in input-ordinal space, even when
the consumer also maintains a dense sequence of selected outputs. -/
structure Accesses (State : Type u) (Actor : Type v) (Reader : Type w) (Kind : Type x) where
  required : Reader → Nat → Kind → Prop
  occurred : Reader → Nat → Kind → Frame State Actor → Prop
  frontier : State → Reader → Kind → Nat

variable {State : Type u} {Actor : Type v} {Reader : Type w} {Kind : Type x}
variable {step : State → Actor → State → Prop} {initial s : State}
variable {frames : List (Frame State Actor)}
variable {access : Accesses State Actor Reader Kind}

/-- The consumer proves the local crossing rule on its actual transitions.
Its premises use a reachable prefix, allowing reuse of source invariants.
The rule gets no completed endpoints from a hypothetical future state. -/
structure Binding (access : Accesses State Actor Reader Kind)
    (step : State → Actor → State → Prop) (initial : State) : Prop where
  empty : ∀ reader kind, access.frontier initial reader kind = 0
  crossing : ∀ {s action t reader old kind},
    Reachable (fun a b => ∃ op, step a op b) initial s →
    step s action t →
    access.required reader old kind →
    access.frontier s reader kind ≤ old →
    old < access.frontier t reader kind →
    access.occurred reader old kind ⟨s, action, t⟩

/-- An endpoint must occur at a concrete index of this very trace. The proof
finds a crossing from the initial empty prefix, without requiring that
intermediate frontier approximations never decrease. -/
theorem Binding.find (map : Binding access step initial)
    (run : Trace step initial s frames) {reader : Reader} {old : Nat} {kind : Kind}
    (needed : access.required reader old kind) (covered : old < access.frontier s reader kind) :
    ∃ i : Fin frames.length, access.occurred reader old kind (frames.get i) := by
  induction run with
  | initial => simp [map.empty] at covered
  | @append before after history action prior edge ih =>
    by_cases earlier : old < access.frontier before reader kind
    · obtain ⟨i, seen⟩ := ih earlier
      refine ⟨⟨i.val, by simp; omega⟩, ?_⟩
      simpa [List.get_eq_getElem, List.getElem_append_left i.isLt] using seen
    · refine ⟨⟨history.length, by simp⟩, ?_⟩
      simpa [List.get_eq_getElem] using map.crossing prior.reachable edge needed
        (Nat.le_of_not_gt earlier) covered

/-- Find an endpoint strictly before another indexed occurrence in the same trace. -/
theorem Binding.find_before (map : Binding access step initial)
    (run : Trace step initial s frames) (i : Fin frames.length)
    {reader : Reader} {old : Nat} {kind : Kind}
    (needed : access.required reader old kind)
    (covered : old < access.frontier (frames.get i).before reader kind) :
    ∃ j : Fin frames.length, j.val < i.val ∧ access.occurred reader old kind (frames.get j) := by
  obtain ⟨j, seen⟩ := map.find (run.before_at i) needed covered
  have earlier : j.val < i.val := by
    exact Nat.lt_of_lt_of_le j.isLt (by rw [List.length_take]; exact Nat.min_le_left _ _)
  refine ⟨⟨j.val, Nat.lt_trans earlier i.isLt⟩, earlier, ?_⟩
  simpa [List.get_eq_getElem] using seen

/-- A credit/report/retirement supplies a bound in input ordinals. Bind the
bound at the cut to the occurrence of every required endpoint in its past. -/
theorem Binding.prefix_before
    (map : Binding access step initial) (run : Trace step initial s frames)
    {reader : Reader} {old bound : Nat} (inside : old < bound)
    (frontiers : ∀ kind, access.required reader old kind → bound ≤ access.frontier s reader kind) :
    ∀ kind, access.required reader old kind →
      ∃ i : Fin frames.length, access.occurred reader old kind (frames.get i) :=
  fun kind needed => map.find run needed (Nat.lt_of_lt_of_le inside (frontiers kind needed))

/-- The successful room test and the actual observed credit protect every
earlier generation at the overwritten slot. Each reader's required endpoint
has a witness strictly before this cut, independently of the scan schedule. -/
theorem Binding.before_overwrite {readers : Nat} {access : Accesses State Actor (Fin readers) Kind}
    (map : Binding access step initial) (run : Trace step initial s frames)
    {credit : Credit readers} {count : Nat} {done : Fin readers → Nat}
    (sound : credit.Sound count done)
    {capacity old next observed : Nat} (earlier : old < next)
    (sameSlot : old % capacity = next % capacity) (room : next - observed < capacity)
    (observedBound : observed ≤ credit.head)
    (frontiers : ∀ reader kind, access.required reader old kind →
      done reader ≤ access.frontier s reader kind) :
    ∀ reader kind, access.required reader old kind →
      ∃ i : Fin frames.length, access.occurred reader old kind (frames.get i) := by
  intro reader
  have credited := previousAtSlot_lt_credit earlier sameSlot room
  have reachesReader := Nat.le_trans observedBound (sound.headBound reader)
  exact map.prefix_before run (Nat.lt_of_lt_of_le credited reachesReader) (frontiers reader)

#assert_proof_axioms Trace.reachable
#assert_proof_axioms Trace.before_at
#assert_proof_axioms Trace.edge_at
#assert_proof_axioms Trace.of_replay
#assert_proof_axioms Binding.find
#assert_proof_axioms Binding.find_before
#assert_proof_axioms Binding.prefix_before
#assert_proof_axioms Binding.before_overwrite

end CommVerify.Readers.Reuse
