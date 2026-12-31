import AMFairCases

/-! Suppress selected sites in the native round-robin tape. Every retained
    pair recurs, and the selected and idle-projected attempts are fresh. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Omit

open Q1.Progress
open Q1.Progress.Evening (Current provideCurrent)

set_option maxRecDepth 32768
set_option maxHeartbeats 4800000

private def schedule (B : Launch) (ban : D × Site → Prop) [DecidablePred ban] (i : Nat) : Choice :=
  let k := cycle (Pair.order B) (0, .idle) i
  ⟨k.1, fresh (if ban k then .idle else k.2)⟩

/-- All prefixes read current fields. Continuously waiting retained sites
    on either channel are offered, even if the resulting run never ends. -/
theorem removePairs (B : Launch) (ban : D × Site → Prop) [decision : DecidablePred ban]
    (keepIdle : ∀ c, ¬ ban (c,.idle)) :
    ∃ f : Nat → Choice, let v := play B f
      (∀ n, Current v n) ∧ ReadsLegal v ∧ SettledSamples v ∧
        (∀ c i, ¬ ban (c,(v.channel c).site i)) ∧
        ∀ c k, ¬ ban (c,k) → (v.channel c).Offered k := by
  let v := play B (schedule B ban)
  have latest (c : D) (i : Nat) : (v.channel c).values i = current ((v.channel c).cut i) := by
    change (v.state i c).values _ (((schedule B ban i).atChannel c)) = _
    unfold Choice.atChannel
    split <;> exact World.latestValues _ _ _
  have currentAt (n : Nat) : Current v n := fun c i _ => latest c i
  have legal : ReadsLegal v :=
    (prefixes_iff (v := v) rfl).mpr (fun n => provideCurrent rfl (currentAt n))
  have settled : SettledSamples v :=
    settledOfVisible (fun c => Run.latest (u := v.channel c) (latest c))
  refine ⟨schedule B ban, currentAt, legal, settled, ?_, ?_⟩
  · intro c i
    let pair := cycle (Pair.order B) (0, .idle) i
    change ¬ ban (c,(((schedule B ban i).atChannel c).site))
    by_cases eq : pair.1 = c
    · subst c
      by_cases no : ban pair
      · simpa [schedule,Choice.atChannel,fresh,show ban (cycle (Pair.order B) (0,.idle) i) from no,
          pair] using keepIdle pair.1
      simp [schedule,Choice.atChannel,fresh,show ¬ ban (cycle (Pair.order B) (0,.idle) i) from no,
        pair]
    · unfold pair at eq
      simpa [schedule,Choice.atChannel,eq,fresh] using keepIdle c
  intro c k keep n waiting
  have member : (c, k) ∈ Pair.order B := List.mem_flatMap.mpr
    ⟨c, List.mem_finRange _, List.mem_map.mpr ⟨k, listed (waiting n (Nat.le_refl _)), rfl⟩⟩
  obtain ⟨i, late, hit⟩ := repeats (0, .idle) member n
  refine ⟨i, late, ?_⟩
  change ((schedule B ban i).atChannel c).site = k
  simp [schedule, Choice.atChannel, hit, fresh, keep]

theorem removeWhere (B : Launch) (ban : Site → Prop) [decision : DecidablePred ban]
    (keepIdle : ¬ ban .idle) :
    ∃ f : Nat → Choice, let v := play B f
      (∀ n, Current v n) ∧ ReadsLegal v ∧ SettledSamples v ∧
        (∀ c i, ¬ ban ((v.channel c).site i)) ∧
        ∀ c k, ¬ ban k → (v.channel c).Offered k :=
  removePairs B (fun p => ban p.2) (decision := fun p => decision p.2) (fun _ => keepIdle)

theorem remove (B : Launch) (absent : Site) (busy : absent ≠ .idle) :
    ∃ f : Nat → Choice, let v := play B f
      ReadsLegal v ∧ SettledSamples v ∧ (∀ c i, (v.channel c).site i ≠ absent) ∧
        ∀ c k, k ≠ absent → (v.channel c).Offered k := by
  obtain ⟨f, _, legal, settled, excluded, offered⟩ :=
    removeWhere B (fun k => k = absent)
      (decision := fun k => inferInstanceAs (Decidable (k = absent))) (Ne.symm busy)
  exact ⟨f, legal, settled, excluded, offered⟩

#assert_proof_axioms removePairs
#assert_proof_axioms removeWhere
#assert_proof_axioms remove
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Omit
