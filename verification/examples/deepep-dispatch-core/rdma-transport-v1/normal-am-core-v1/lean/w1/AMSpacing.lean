import AMBounds

/-! A geometric test for the existence of a common program order.
Only distinct issued groups and fixed active instants need testing.
An exact tie at a boundary does not create a reversal. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Issue Event Posting Ended active deposit)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {B : Launch} {v : Pair.Trace B}

def Stationary (p : Posting v) (j : Event p) :=
  ¬ ∃ x : p.Written, ∃ f : F, j = deposit p x f

def Apart (p : Posting v) (bound : Ended v → Nat) (x y : p.Written) :=
  EndsBy p bound x y.val.start ∨ EndsBy p bound y x.val.start

theorem otherGroup (p : Posting v) {x y : p.Written} (ne : x ≠ y) (f : F) :
    ¬ ∃ g : F, deposit p x f = deposit p y g := by
  rintro ⟨g,h⟩
  have pair : (x,f) = (y,g) :=
    Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
  exact ne (Prod.mk.inj pair).1

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {C : (Issue v → Nat) → Prop} {bound : Ended v → Nat}

local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "firstS" => raw u.bytes cold p Issue.start

def Outside (bound : Ended v → Nat) (x : p.Written) (j : Event p) :=
  stamp firstS j ≤ x.val.start ∨ EndsBy p bound x (stamp firstS j)

structure Spacing (bound : Ended v → Nat) : Prop where
  deposits : ∀ x y : p.Written, x ≠ y → Apart p bound x y
  instants : ∀ (x : p.Written) j, active base j → Stationary p j → Outside u cold p bound x j

theorem stationaryStamp {j : Event p} (still : Stationary p j) (tick : Issue v → Nat) :
    stamp (trial tick) j = stamp firstS j := by
  rcases stampCases u.bytes cold p j with same|post
  · exact same tick
  exact (still post).elim

theorem spacingOfNoFlip (safe : NoFlip u cold p bound) : Spacing u cold p bound := by
  constructor
  · intro x y ne
    by_cases xy : EndsBy p bound x y.val.start
    · exact .inl xy
    apply Or.inr
    apply Classical.byContradiction
    intro yx
    apply safe (deposit p x .domain) (deposit p y .domain)
      (depositActive u.bytes cold p x .domain) (depositActive u.bytes cold p y .domain)
    · refine .inr ⟨y,.domain,rfl,otherGroup p ne .domain,?_⟩
      rw [depositStamp]
      exact yx
    refine .inr ⟨x,.domain,rfl,otherGroup p (Ne.symm ne) .domain,?_⟩
    rw [depositStamp]
    exact xy
  intro x j live still
  by_cases le : stamp firstS j ≤ x.val.start
  · exact .inl le
  apply Or.inr
  apply Classical.byContradiction
  intro late
  apply safe (deposit p x .domain) j (depositActive u.bytes cold p x .domain) live
  · apply Or.inl
    rw [depositStamp]
    exact Nat.lt_of_not_ge le
  exact .inr ⟨x,.domain,rfl,fun hit => still ⟨x,hit⟩,late⟩

theorem depositNoFlip (limits : ClockLimits p C bound) (space : Spacing u cold p bound)
    (x : p.Written) (f : F) (j : Event p) (live : active base j)
    (ij : MayPrecede u cold p bound (deposit p x f) j) :
    ¬ MayPrecede u cold p bound j (deposit p x f) := by
  intro ji
  obtain ⟨a,ma,lt⟩ := (mayPrecede_iff u cold p limits _ _).mp ij
  obtain ⟨b,mb,gt⟩ := (mayPrecede_iff u cold p limits _ _).mp ji
  rw [depositStamp] at lt gt
  by_cases still : Stationary p j
  · rw [stationaryStamp u cold p still a] at lt
    rw [stationaryStamp u cold p still b] at gt
    rcases space.instants x j live still with first|last
    · exact Nat.not_lt_of_ge (Nat.le_trans first (limits.lower a ma x)) lt
    exact Nat.not_lt_of_ge (endsBy_upper p limits last mb) gt
  have post : ∃ y : p.Written, ∃ g : F, j = deposit p y g := Classical.byContradiction still
  obtain ⟨y,g,rfl⟩ := post
  rw [depositStamp] at lt gt
  have ne : x ≠ y := by
    rintro rfl
    exact Nat.lt_irrefl _ lt
  rcases space.deposits x y ne with xy|yx
  · exact Nat.not_lt_of_ge (Nat.le_trans (endsBy_upper p limits xy mb) (limits.lower b mb y)) gt
  exact Nat.not_lt_of_ge (Nat.le_trans (endsBy_upper p limits yx ma) (limits.lower a ma x)) lt

theorem noFlipSpacing_iff (limits : ClockLimits p C bound) :
    NoFlip u cold p bound ↔ Spacing u cold p bound := by
  refine ⟨spacingOfNoFlip u cold p,?_⟩
  intro space i j left right ij ji
  rcases ij with forward|⟨x,f,rfl,other,late⟩
  · rcases ji with back|⟨x,f,rfl,other,late⟩
    · exact Nat.not_lt_of_ge (Nat.le_of_lt forward) back
    exact depositNoFlip u cold p limits space x f j right (.inl forward)
      (.inr ⟨x,f,rfl,other,late⟩)
  exact depositNoFlip u cold p limits space x f i left ji
    (.inr ⟨x,f,rfl,other,late⟩)

theorem compatibleSpacing_iff (limits : ClockLimits p C bound) :
    Compatible u cold p C ↔ Spacing u cold p bound :=
  (compatibleBounds_iff u cold p limits).trans (noFlipSpacing_iff u cold p limits)

theorem commonSpacing_iff (limits : ClockLimits p C bound) :
    (∃ R, Works u cold p C R) ↔
      (∀ e : Ended v, bound e ≤ e.last) ∧ Spacing u cold p bound := by
  rw [commonBounds_iff u cold p limits,noFlipSpacing_iff u cold p limits]

theorem commonByRead_iff :
    (∃ R, Works u cold p (ByRead p) R) ↔ Spacing u cold p Ended.last := by
  rw [commonSpacing_iff u cold p (readLimits p)]
  exact ⟨And.right,fun h => ⟨fun _ => Nat.le_refl _,h⟩⟩

theorem commonDelay_iff :
    (∃ R, Works u cold p (Delay p) R) ↔ Spacing u cold p (fun e => e.last-1) := by
  rw [commonSpacing_iff u cold p (strictLimits p)]
  exact ⟨And.right,fun h => ⟨fun e => Nat.sub_le e.last 1,h⟩⟩

#assert_proof_axioms otherGroup
#assert_proof_axioms stationaryStamp
#assert_proof_axioms spacingOfNoFlip
#assert_proof_axioms depositNoFlip
#assert_proof_axioms noFlipSpacing_iff
#assert_proof_axioms compatibleSpacing_iff
#assert_proof_axioms commonSpacing_iff
#assert_proof_axioms commonByRead_iff
#assert_proof_axioms commonDelay_iff
#print axioms commonByRead_iff
#print axioms commonDelay_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
