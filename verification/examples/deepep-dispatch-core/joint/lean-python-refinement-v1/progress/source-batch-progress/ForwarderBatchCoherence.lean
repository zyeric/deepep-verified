import ForwarderBatchCache

namespace N9.ForwarderBatch

def Event.acquiredTail (src : Source) : Event → Option Nat
  | .pollSource candidate (some tail) => if candidate = src then some tail else none
  | _ => none

/-- Real acquire occurrences for one source lane, in chronological order.
A cache hit that issues no load does not contribute a sample. -/
def acquiredTails (frames : List Frame) (src : Source) : List Nat :=
  frames.filterMap (fun frame => frame.action.acquiredTail src)

private theorem acquiredTails_append (frames : List Frame) (frame : Frame) (src : Source) :
    acquiredTails (frames ++ [frame]) src =
      acquiredTails frames src ++ (frame.action.acquiredTail src).toList := by
  simp only [acquiredTails, List.filterMap_append]
  cases sampled : frame.action.acquiredTail src <;> simp [sampled]

theorem cached_tail_is_last_acquire {cfg : Inputs} {s : State} {frames : List Frame}
    (run : Run cfg s frames) (src : Source) :
    s.rdmaTail src = (acquiredTails frames src).getLast?.getD program.rdmaTailInit := by
  induction run with
  | initial => rfl
  | @append before _ _ _ _ edge ih =>
    rw [acquiredTails_append, List.getLast?_append]
    cases edge with
    | @poll sample _ _ =>
      by_cases selected : src = before.candidate
      · subst src
        cases sample with
        | none => simpa [State.polled, State.polledTail, Event.acquiredTail] using ih
        | some tail => simp [State.polled, State.polledTail, Event.acquiredTail]
      · cases sample <;> simpa [State.polled, Event.acquiredTail, selected, Ne.symm selected] using ih
    | outer | readNvlHead | room | inspect | skip | copy | waited | report | publish | retire =>
      exact ih

def CoherentAcquires (frames : List Frame) : Prop :=
  ∀ src, (acquiredTails frames src).Pairwise (· ≤ ·)

/-- Each sampled word can be supplied by the same or a later publication
of this address. The publication history is an external per-address witness. -/
def OrderedReadsFrom (frames : List Frame) (src : Source) : Prop :=
  ∃ publications : List Nat, publications.Pairwise (· ≤ ·) ∧
    ∃ origin : Fin (acquiredTails frames src).length → Fin publications.length,
      (∀ i j, i.val ≤ j.val → (origin i).val ≤ (origin j).val) ∧
      ∀ i, (acquiredTails frames src)[i.val] = publications[(origin i).val]

theorem coherent_of_ordered_reads {frames : List Frame}
    (reads : ∀ src, OrderedReadsFrom frames src) : CoherentAcquires frames := by
  intro src
  obtain ⟨publications, published, origin, ordered, word⟩ := reads src
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj earlier
  let a : Fin (acquiredTails frames src).length := ⟨i, hi⟩
  let b : Fin (acquiredTails frames src).length := ⟨j, hj⟩
  change (acquiredTails frames src)[a.val] ≤ (acquiredTails frames src)[b.val]
  rw [word a, word b]
  have order := ordered a b (Nat.le_of_lt earlier)
  by_cases distinct : (origin a).val < (origin b).val
  · exact published.rel_getElem_of_lt (origin a).isLt (origin b).isLt distinct
  · have equal : (origin a).val = (origin b).val := by omega
    simp [equal]

theorem coherent_prefix_healthy {cfg : Inputs} {s : State} {frames : List Frame}
    (run : Run cfg s frames) (coherent : CoherentAcquires frames) : s.cacheHealthy := by
  induction run with
  | initial => exact healthy_initial cfg
  | @append before after history event prior edge ih =>
    have ordered (src : Source) :=
      List.pairwise_append.mp (by rw [← acquiredTails_append]; exact coherent src)
    have past : CoherentAcquires history := fun src => (ordered src).1
    apply healthy_step (reached_invariant prior.reachable) edge (ih past)
    cases event with
    | pollSource src sample =>
      cases sample with
      | none => trivial
      | some tail =>
        change before.rdmaTail src ≤ tail
        rw [cached_tail_is_last_acquire prior]
        cases latest : (acquiredTails history src).getLast? with
        | none => simp
        | some value =>
          exact (ordered src).2.2 value (List.mem_of_getLast? latest) tail
            (by simp [Event.acquiredTail])
    | enterOuterBody | readNvlHead | hasNvlRoom | inspect | skip | copyToNvl | fullWait
      | batchStore | publishNvl | retire => trivial

theorem cached_within_publications {cfg : Inputs} {s : State} {frames : List Frame}
    (run : Run cfg s frames) (published : Source → Nat)
    (covered : ∀ src value, value ∈ acquiredTails frames src → value ≤ published src) :
    ∀ src, s.rdmaTail src ≤ published src := by
  intro src
  rw [cached_tail_is_last_acquire run]
  cases latest : (acquiredTails frames src).getLast? with
  | none => simp
  | some value => exact covered src value (List.mem_of_getLast? latest)

#assert_proof_axioms cached_tail_is_last_acquire
#assert_proof_axioms coherent_of_ordered_reads
#assert_proof_axioms coherent_prefix_healthy
#assert_proof_axioms cached_within_publications

end N9.ForwarderBatch
