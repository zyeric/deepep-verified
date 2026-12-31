import AMMaxRange

/-! Edgewise safety of the control stamp under retiming. One written
issue has a single coordinate shared by all its fields. A coordinate
can affect the comparison only when the left endpoint is a deposit
and the right endpoint is outside that same group. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Issue Posting Ended active deposit)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

/-- The upper bound predicate can be empty on a coordinate. If the
bound fails at n above start, moving that one coordinate to n+1 is legal. -/
structure PairLimits (p : Posting v) (C : (Issue v → Nat) → Prop)
    (cap : p.Written → Nat → Prop) : Prop where
  initial : C Issue.start
  lower : ∀ tick, C tick → ∀ x : p.Written, x.val.start ≤ tick x.val
  upper : ∀ tick, C tick → ∀ x n, cap x n → tick x.val ≤ n
  over : ∀ (x : p.Written) (n : Nat), x.val.start ≤ n → ¬ cap x n → C (singleTick x.val (n+1))

theorem readPair (p : Posting v) : PairLimits p (ByRead p) (EndsBy p Ended.last) := by
  have lim := readLimits p
  refine ⟨lim.initial,lim.lower,fun _ mem _ _ h => endsBy_upper p lim h mem,?_⟩
  intro x n le out
  apply (singleByRead_iff p x (n+1)).mpr
  exact ⟨Nat.le_trans le (Nat.le_succ _),fun e hit => Nat.lt_of_not_ge (fun hi => out ⟨e,hit,hi⟩)⟩

theorem delayPair (p : Posting v) :
    PairLimits p (Delay p) (EndsBy p (fun e => e.last-1)) := by
  have lim := strictLimits p
  refine ⟨lim.initial,lim.lower,fun _ mem _ _ h => endsBy_upper p lim h mem,?_⟩
  intro x n le out
  apply (singleDelay_iff p x (n+1)).mpr
  refine ⟨Nat.le_trans le (Nat.le_succ _),?_⟩
  intro e hit
  have lo : ¬ e.last-1 ≤ n := fun hi => out ⟨e,hit,hi⟩
  omega

theorem pairInter (p : Posting v) {C D : (Issue v → Nat) → Prop}
    {A L : p.Written → Nat → Prop} (first : PairLimits p C A) (second : PairLimits p D L) :
    PairLimits p (fun tick => C tick ∧ D tick) (fun x n => A x n ∨ L x n) := by
  refine ⟨⟨first.initial,second.initial⟩,fun a h => first.lower a h.1,?_,?_⟩
  · rintro a ⟨ma,mb⟩ x n (left|right)
    · exact first.upper a ma x n left
    exact second.upper a mb x n right
  intro x n le out
  exact ⟨first.over x n le (fun m => out (.inl m)),second.over x n le (fun m => out (.inr m))⟩

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) {C : (Issue v → Nat) → Prop} {cap : p.Written → Nat → Prop}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "earlyS" => raw u.bytes cold p Issue.start
local notation "plusS" => raw u.bytes cold p startPlusOne
local notation "wide" => MaxWindow u cold p
local notation "narrow" => MaxStrict u cold p

def FixedBy (x : p.Written) (n : Nat) := ∃ m, NextFixed u cold p x m ∧ m ≤ n

theorem maxPair : PairLimits p wide (FixedBy u cold p) := by
  refine ⟨(startStrict u cold p).1,fun _ h => h.lower,?_,?_⟩
  · rintro a ma x n ⟨m,first,le⟩
    exact Nat.le_trans (ma.upper x m first) le
  intro x n le out
  apply windowSingle u cold p x (n+1)
  exact ⟨Nat.le_trans le (Nat.le_succ _),fun m first => Nat.lt_of_not_ge (fun hi => out ⟨m,first,hi⟩)⟩

theorem maxStrictPair :
    PairLimits p narrow (fun x n => FixedBy u cold p x n ∨ EndsBy p (fun e => e.last-1) x n) :=
  pairInter p (maxPair u cold p) (delayPair p)

def RobustFor (C : (Issue v → Nat) → Prop) (i j : Event p) :=
  ∀ tick, C tick → stamp (trial tick) i ≤ stamp (trial tick) j

abbrev Robust := RobustFor u cold p (ByRead p)
abbrev StrictRobust := RobustFor u cold p (Delay p)
abbrev MaxRobust := RobustFor u cold p wide
abbrev MaxStrictRobust := RobustFor u cold p narrow

def CoordLE (cap : p.Written → Nat → Prop) (i j : Event p) :=
  stamp earlyS i ≤ stamp earlyS j ∧
    ∀ (x : p.Written) (f : F), i = deposit p x f →
      (∃ g : F, j = deposit p x g) ∨ cap x (stamp earlyS j)

theorem coordDeposit_iff (lim : PairLimits p C cap) (x : p.Written) (f : F) (j : Event p) :
    RobustFor u cold p C (deposit p x f) j ↔
      (∃ g : F, j = deposit p x g) ∨ cap x (stamp earlyS j) := by
  constructor
  · intro good
    by_cases together : ∃ g : F, j = deposit p x g
    · exact .inl together
    apply Or.inr
    apply Classical.byContradiction
    intro out
    have le := good _ lim.initial
    rw [depositStamp] at le
    have step := good _ (lim.over x _ le out)
    rw [depositStamp,singleHere,stampOutside u.bytes cold p x _ j together] at step
    exact Nat.not_succ_le_self _ step
  rintro (⟨g,rfl⟩|hi) a ma
  · exact Nat.le_of_eq ((depositStamp u.bytes cold p a x f).trans
      (depositStamp u.bytes cold p a x g).symm)
  rw [depositStamp]
  exact Nat.le_trans (lim.upper a ma x _ hi) (stampStart u.bytes cold p a (lim.lower a ma) j)

theorem coord_iff (lim : PairLimits p C cap) (i j : Event p) :
    RobustFor u cold p C i j ↔ CoordLE u cold p cap i j := by
  constructor
  · intro good
    refine ⟨good _ lim.initial,?_⟩
    rintro x f rfl
    exact (coordDeposit_iff u cold p lim x f j).mp good
  rintro ⟨le,post⟩
  rcases stampCases u.bytes cold p i with fixed|⟨x,f,rfl⟩
  · intro a ma
    rw [fixed a]
    exact Nat.le_trans le (stampStart u.bytes cold p a (lim.lower a ma) j)
  exact (coordDeposit_iff u cold p lim x f j).mpr (post x f rfl)

theorem robust_iff (i j : Event p) :
    Robust u cold p i j ↔ CoordLE u cold p (EndsBy p Ended.last) i j :=
  coord_iff u cold p (readPair p) i j

theorem strictRobust_iff (i j : Event p) :
    StrictRobust u cold p i j ↔ CoordLE u cold p (EndsBy p (fun e => e.last-1)) i j :=
  coord_iff u cold p (delayPair p) i j

theorem maxRobust_iff (i j : Event p) :
    MaxRobust u cold p i j ↔ CoordLE u cold p (FixedBy u cold p) i j :=
  coord_iff u cold p (maxPair u cold p) i j

theorem maxStrictRobust_iff (i j : Event p) :
    MaxStrictRobust u cold p i j ↔ CoordLE u cold p
      (fun x n => FixedBy u cold p x n ∨ EndsBy p (fun e => e.last-1) x n) i j :=
  coord_iff u cold p (maxStrictPair u cold p) i j

theorem robustDeposit_iff (x : p.Written) (f : F) (j : Event p) :
    Robust u cold p (deposit p x f) j ↔
      (∃ g : F, j = deposit p x g) ∨ EndsBy p Ended.last x (stamp earlyS j) :=
  coordDeposit_iff u cold p (readPair p) x f j

theorem robustBetween_iff (x y : p.Written) (f g : F) :
    Robust u cold p (deposit p x f) (deposit p y g) ↔
      x = y ∨ EndsBy p Ended.last x y.val.start := by
  rw [robustDeposit_iff,depositStamp]
  constructor
  · rintro (hit|bound)
    · exact .inl (Classical.byContradiction (fun ne => otherGroup p (Ne.symm ne) g hit))
    exact .inr bound
  rintro (rfl|bound)
  · exact .inl ⟨g,rfl⟩
  exact .inr bound

theorem robustOpen_iff (x : p.Written) (f : F) (j : Event p)
    (none : ∀ e : Ended v, e.issue ≠ x.val) :
    Robust u cold p (deposit p x f) j ↔ ∃ g : F, j = deposit p x g := by
  rw [robustDeposit_iff]
  exact ⟨fun h => h.elim id (fun ⟨e,eq,_⟩ => (none e eq).elim),Or.inl⟩

theorem robustFixed_iff {i : Event p} (j : Event p) (fixed : Stationary p i) :
    Robust u cold p i j ↔ stamp earlyS i ≤ stamp earlyS j := by
  rw [robust_iff]
  exact ⟨And.left,fun h => ⟨h,fun x f hit => (fixed ⟨x,f,hit⟩).elim⟩⟩

/-- The target alone needs to be active. A violation is a strict
comparison in the opposite direction, so maxSplit applies to j. -/
theorem maxRobustTwo_iff (i j : Event p) (live : active base j) :
    MaxRobust u cold p i j ↔
      stamp earlyS i ≤ stamp earlyS j ∧ stamp plusS i ≤ stamp plusS j := by
  constructor
  · exact fun h => ⟨h _ (startStrict u cold p).1,h _ (plusStrict u cold p).1⟩
  rintro ⟨early,later⟩ a ma
  apply Nat.le_of_not_lt
  intro lt
  rcases maxSplit u cold p ma j i live lt with first|⟨_,_,plus⟩
  · exact Nat.not_lt_of_ge early first
  exact Nat.not_lt_of_ge later plus

theorem maxStrictRobustTwo_iff (i j : Event p) (live : active base j) :
    MaxStrictRobust u cold p i j ↔
      stamp earlyS i ≤ stamp earlyS j ∧ stamp plusS i ≤ stamp plusS j := by
  constructor
  · exact fun h => ⟨h _ (startStrict u cold p),h _ (plusStrict u cold p)⟩
  exact fun both a mem => (maxRobustTwo_iff u cold p i j live).mpr both a mem.1

#assert_proof_axioms readPair
#assert_proof_axioms delayPair
#assert_proof_axioms pairInter
#assert_proof_axioms maxPair
#assert_proof_axioms maxStrictPair
#assert_proof_axioms coordDeposit_iff
#assert_proof_axioms coord_iff
#assert_proof_axioms robust_iff
#assert_proof_axioms strictRobust_iff
#assert_proof_axioms maxRobust_iff
#assert_proof_axioms maxStrictRobust_iff
#assert_proof_axioms robustDeposit_iff
#assert_proof_axioms robustBetween_iff
#assert_proof_axioms robustOpen_iff
#assert_proof_axioms robustFixed_iff
#assert_proof_axioms maxRobustTwo_iff
#assert_proof_axioms maxStrictRobustTwo_iff
#print axioms robust_iff
#print axioms maxRobustTwo_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
