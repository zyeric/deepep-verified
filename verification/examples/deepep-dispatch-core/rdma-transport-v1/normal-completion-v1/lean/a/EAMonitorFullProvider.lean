import EAMonitorFull
import EAProvider

/-! The strict check supplies all the parent contracts at once. The table at
the final cut still answers origin queries for every earlier effective read.
A late cut cannot fill in a missing value for an earlier sample. -/
namespace Q1.Progress.Evening.Monitor.AllWords
open CreditBridge CreditBridge.Lift Viability
variable {l : Launch} {v : Pair.Trace l} {c : D} {w : Word} {lane : L} {i j n : Nat}

theorem provider_iff (cold : v.state 0 = Pair.initial l) (n : Nat) :
    (atTime v n).strict = none ↔ Provider v n := by
  rw [full_pass cold]
  exact ⟨provide cold,fun h => (full_iff cold n).mpr ⟨h.accepted,h.words⟩⟩

theorem past (cold : v.state 0 = Pair.initial l) (le : i ≤ n) (c w lane j) :
    ((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane) = some j ↔
      Birth (v.channel c) i w lane j := by
  rw [(correct cold n).ledger]
  change (record (v.channel c) n w).lookup _ = _ ↔ _
  have mono (a b : Nat) (lt : a ≤ b) := Evening.monotone (v.channel c) w lt
  unfold record
  rw [record_iff (f := fun t => w.value ((v.channel c).cut t)) mono]
  constructor
  · rintro ⟨_,eq,earlier⟩
    refine ⟨Nat.le_of_not_gt ?_,eq,earlier⟩
    exact fun gt => Nat.not_lt_of_ge (valueBound (v.channel c) i w lane) (earlier i gt)
  exact fun h => ⟨Nat.le_trans h.earlier le,h.value,h.first⟩

theorem past_present (cold : v.state 0 = Pair.initial l) (le : i ≤ n) (c w lane) :
    (((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane)).isSome = true ↔
      Origin (v.channel c) i w lane := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨j,eq⟩
    have h := (past cold le c w lane j).mp eq
    exact ⟨j,h.earlier,h.value⟩
  intro ok
  obtain ⟨j,h⟩ := ok.birth
  exact ⟨j,(past cold le c w lane j).mpr h⟩

theorem bad_read (cold : v.state 0 = Pair.initial l) (alarm : (atTime v n).noOrigin = some i) :
    i < n ∧ Backed v i ∧ ∃ c w lane, AtRead (v.channel c) i w lane ∧
      inspect (atTime v i).ledger (v.offer i) c lane =
        some (w,(v.channel c).values i w lane,none) ∧
      ((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane) = none := by
  obtain ⟨lt,prior,bad⟩ := (words_first cold n i).mp alarm
  have no : endpoints (atCut v i) (v.offer i) = false :=
    Bool.eq_false_iff.mpr (fun yes => bad ((endpoints_iff v i).mp yes))
  obtain ⟨c,w,lane,asked,miss⟩ := missing (v := v) (i := i) no
  refine ⟨lt,prior,c,w,lane,asked,by rw [(correct cold i).ledger,miss],?_⟩
  cases found : ((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane) with
  | none => rfl
  | some j =>
    have birth := (past cold (Nat.le_of_lt lt) c w lane j).mp found
    have ok := (birth_iff (v := v) (c := c) asked j).mpr birth
    have impossible : (none : Option Nat) = some j :=
      congrArg (fun z : Word × Nat × Option Nat => z.2.2) (Option.some.inj (miss.symm.trans ok))
    exact nomatch impossible

theorem query (cold : v.state 0 = Pair.initial l) (ok : (atTime v n).strict = none)
    (lt : i < n) (asked : AtRead (v.channel c) i w lane) :
    ∃ j, ((atTime v n).ledger.book c w).lookup ((v.channel c).values i w lane) = some j ∧
      Birth (v.channel c) i w lane j ∧
      (j = 0 ∨ ∃ t, j = t+1 ∧ t < i ∧ (v.offer t).channel = c ∧
        w.value ((v.channel c).cut t) < (v.channel c).values i w lane) := by
  obtain ⟨j,h,_,source⟩ := ((provider_iff cold n).mp ok).words.lookup lt asked
  exact ⟨j,(past cold (Nat.le_of_lt lt) c w lane j).mpr h,h,source⟩

#assert_proof_axioms provider_iff
#assert_proof_axioms past
#assert_proof_axioms past_present
#assert_proof_axioms bad_read
#assert_proof_axioms query
end Q1.Progress.Evening.Monitor.AllWords
