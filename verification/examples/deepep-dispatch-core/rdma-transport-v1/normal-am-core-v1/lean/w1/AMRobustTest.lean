import AMRobust

/-! For one fixed event pair, a single admissible comparison suffices.
The choice of clock depends on this pair. Membership and endpoint
existence are propositions and need not be decidable on an infinite run. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Issue Posting Ended active deposit)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {C D : (Issue v → Nat) → Prop} {A L : p.Written → Nat → Prop}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "earlyS" => raw u.bytes cold p Issue.start

noncomputable def challenge (C : (Issue v → Nat) → Prop) (i j : Event p) : Issue v → Nat :=
  match i with
  | .inr (.inr (.inl (.inl z))) =>
    let a := singleTick z.1.val (stamp earlyS j + 1)
    if C a then a else Issue.start
  | _ => Issue.start

theorem challengeAllowed (lim : PairLimits p C A) (i j : Event p) :
    C (challenge u cold p C i j) := by
  rcases i with left | buf | (z|r) | rest
  · exact lim.initial
  · exact lim.initial
  · let a := singleTick z.1.val (stamp earlyS j + 1)
    change C (if C a then a else Issue.start)
    by_cases ok : C a
    · rw [ite_eq_left ok]
      exact ok
    rw [ite_eq_right ok]
    exact lim.initial
  · exact lim.initial
  exact lim.initial

theorem challenge_iff (lim : PairLimits p C A) (i j : Event p) :
    RobustFor u cold p C i j ↔
      stamp (trial (challenge u cold p C i j)) i ≤ stamp (trial (challenge u cold p C i j)) j := by
  refine ⟨fun h => h _ (challengeAllowed u cold p lim i j),?_⟩
  intro test
  by_cases fixed : Stationary p i
  · have early : challenge u cold p C i j = Issue.start := by
      rcases i with left | buf | (z|r) | rest
      · rfl
      · rfl
      · exact (fixed ⟨z.1,z.2,rfl⟩).elim
      · rfl
      rfl
    rw [early] at test
    exact (coord_iff u cold p lim i j).mpr ⟨test,fun x f hit => (fixed ⟨x,f,hit⟩).elim⟩
  have post : ∃ x : p.Written, ∃ f : F, i = deposit p x f := Classical.byContradiction fixed
  obtain ⟨x,f,rfl⟩ := post
  apply (coordDeposit_iff u cold p lim x f j).mpr
  by_cases same : ∃ g : F, j = deposit p x g
  · exact .inl same
  apply Or.inr
  let a := singleTick x.val (stamp earlyS j + 1)
  have eq : challenge u cold p C (deposit p x f) j = if C a then a else Issue.start := rfl
  rw [eq] at test
  by_cases ok : C a
  · rw [ite_eq_left ok] at test
    dsimp only [a] at test
    rw [depositStamp,singleHere,stampOutside u.bytes cold p x _ j same] at test
    exact (Nat.not_succ_le_self _ test).elim
  rw [ite_eq_right ok,depositStamp] at test
  exact Classical.byContradiction (fun out => ok (lim.over x _ test out))

/-- Compare two families directly, even if neither contains the other. -/
theorem robustDifference_iff (one : PairLimits p C A) (two : PairLimits p D L)
    (i j : Event p) :
    RobustFor u cold p C i j ∧ ¬ RobustFor u cold p D i j ↔
      ∃ x : p.Written, ∃ f : F, i = deposit p x f ∧
        (¬ ∃ g : F, j = deposit p x g) ∧ A x (stamp earlyS j) ∧ ¬ L x (stamp earlyS j) := by
  constructor
  · rintro ⟨good,bad⟩
    by_cases fixed : Stationary p i
    · exact (bad ((coord_iff u cold p two i j).mpr
        ⟨good _ one.initial,fun x f hit => (fixed ⟨x,f,hit⟩).elim⟩)).elim
    have post : ∃ x : p.Written, ∃ f : F, i = deposit p x f := Classical.byContradiction fixed
    obtain ⟨x,f,rfl⟩ := post
    have no := fun h => bad ((coordDeposit_iff u cold p two x f j).mpr h)
    have out := fun h => no (.inl h)
    exact ⟨x,f,rfl,out,((coordDeposit_iff u cold p one x f j).mp good).elim (fun h => (out h).elim) id,
      fun h => no (.inr h)⟩
  rintro ⟨x,f,rfl,out,yes,no⟩
  exact ⟨(coordDeposit_iff u cold p one x f j).mpr (.inr yes),
    fun h => no (((coordDeposit_iff u cold p two x f j).mp h).elim (fun hit => (out hit).elim) id)⟩

/-- Strict delivery permits an extra edge precisely when a different
target starts one tick before this issue's final read. -/
theorem strictOnly_iff (i j : Event p) :
    StrictRobust u cold p i j ∧ ¬ Robust u cold p i j ↔
      ∃ e : Ended v, ∃ f : F, i = deposit p (p.done e) f ∧
        (¬ ∃ g : F, j = deposit p (p.done e) g) ∧ e.last = stamp earlyS j + 1 := by
  apply (robustDifference_iff u cold p (delayPair p) (readPair p) i j).trans
  constructor
  · rintro ⟨x,f,src,out,⟨e,hit,lo⟩,bad⟩
    have hi : ¬ e.last ≤ stamp earlyS j := fun le => bad ⟨e,hit,le⟩
    change e.last-1 ≤ stamp earlyS j at lo
    have eq : p.done e = x := Subtype.ext hit
    refine ⟨e,f,?_,?_,by omega⟩
    · rw [eq]
      exact src
    rw [eq]
    exact out
  rintro ⟨e,f,src,out,bound⟩
  refine ⟨p.done e,f,src,out,⟨e,rfl,?_⟩,?_⟩
  · change e.last-1 ≤ stamp earlyS j
    omega
  rintro ⟨y,hit,le⟩
  have eq := y.key e hit
  rw [eq] at le
  omega

/-- At a live target the first fixed upper bound is met exactly
when a deposit starts strictly earlier than the target's earliest stamp. -/
theorem maxOnly_iff (i j : Event p) (live : active base j) :
    MaxRobust u cold p i j ∧ ¬ Robust u cold p i j ↔
      ∃ x : p.Written, ∃ f : F, i = deposit p x f ∧ x.val.start < stamp earlyS j ∧
        ¬ EndsBy p Ended.last x (stamp earlyS j) := by
  apply (robustDifference_iff u cold p (maxPair u cold p) (readPair p) i j).trans
  constructor
  · rintro ⟨x,f,src,_,⟨m,first,hi⟩,bad⟩
    exact ⟨x,f,src,Nat.lt_of_lt_of_le first.1 hi,bad⟩
  rintro ⟨x,f,src,lt,bad⟩
  refine ⟨x,f,src,?_,firstFixed u cold p x _ lt (fixedStart u cold p live),bad⟩
  rintro ⟨g,rfl⟩
  rw [depositStamp] at lt
  exact Nat.lt_irrefl _ lt

#assert_proof_axioms challengeAllowed
#assert_proof_axioms challenge_iff
#assert_proof_axioms robustDifference_iff
#assert_proof_axioms strictOnly_iff
#assert_proof_axioms maxOnly_iff
#print axioms challenge_iff
#print axioms strictOnly_iff
#print axioms maxOnly_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
