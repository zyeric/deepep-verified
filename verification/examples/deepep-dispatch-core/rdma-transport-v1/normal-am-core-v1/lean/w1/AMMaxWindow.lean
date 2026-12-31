import AMFixed

/-! The largest posting windows compatible with the all-start clock.
Every sent issue stops at the very next fixed active instant, if any.
An unfinished issue has no special exemption from a finite next instant.
A completed issue has its take as a fixed upper bound. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Issue Posting Event Ended active deposit)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B}

def startPlusOne (i : Issue v) := i.start + 1

theorem plusDelay (p : Posting v) : Delay p startPlusOne := by
  refine ⟨fun i _ => Nat.le_succ i.start,?_⟩
  intro e
  have low := e.waiting.1
  have high := latestAfter e
  rw [latestAt] at high
  change e.issue.start + 1 < e.last
  omega

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "earlyS" => raw u.bytes cold p Issue.start
local notation "plusS" => raw u.bytes cold p startPlusOne

structure MaxWindow (tick : Issue v → Nat) : Prop where
  lower : ∀ x : p.Written, x.val.start ≤ tick x.val
  upper : ∀ (x : p.Written) n, NextFixed u cold p x n → tick x.val ≤ n

def MaxStrict (tick : Issue v → Nat) := MaxWindow u cold p tick ∧ Delay p tick

theorem startStrict : MaxStrict u cold p Issue.start :=
  ⟨⟨fun _ => Nat.le_refl _,fun _ _ h => Nat.le_of_lt h.1⟩,startDelay p⟩

theorem plusStrict : MaxStrict u cold p startPlusOne :=
  ⟨⟨fun x => Nat.le_succ x.val.start,fun _ _ h => h.1⟩,plusDelay p⟩

theorem maxFixed {tick : Issue v → Nat} (h : MaxWindow u cold p tick)
    (x : p.Written) (n : Nat) (after : x.val.start < n) (point : FixedAt u cold p n) :
    tick x.val ≤ n := by
  obtain ⟨m,first,le⟩ := firstFixed u cold p x n after point
  exact Nat.le_trans (h.upper x m first) le

theorem maxRead {tick : Issue v → Nat} (h : MaxWindow u cold p tick) : ByRead p tick :=
  ⟨fun i sent => h.lower ⟨i,sent⟩,fun e =>
    maxFixed u cold p h (p.done e) e.last e.after (fixedEnd u cold p e)⟩

theorem maxEvent {tick : Issue v → Nat} (h : MaxWindow u cold p tick)
    (i : Event p) (n : Nat) (after : stamp earlyS i < n) (point : FixedAt u cold p n) :
    stamp (trial tick) i ≤ n := by
  rcases stampCases u.bytes cold p i with stable|⟨x,f,rfl⟩
  · rw [stable tick]
    exact Nat.le_of_lt after
  rw [depositStamp] at after
  rw [depositStamp]
  exact maxFixed u cold p h x n after point

/-- Every strict comparison is already strict at start or breaks an
initial tie between a static event and a deposit. The second kind is
visible with a one-step delay of all issues. Two deposits sharing
a start belong to the same issue, hence cannot break that tie. -/
theorem maxSplit {tick : Issue v → Nat} (h : MaxWindow u cold p tick)
    (i j : Event p) (live : active base i) (edge : stamp (trial tick) i < stamp (trial tick) j) :
    stamp earlyS i < stamp earlyS j ∨
      ((∀ a, stamp (trial a) i = stamp earlyS i) ∧ stamp earlyS i = stamp earlyS j ∧
        stamp plusS i < stamp plusS j) := by
  have low := stampStart u.bytes cold p tick h.lower i
  rcases Nat.lt_trichotomy (stamp earlyS i) (stamp earlyS j) with lt|eq|gt
  · exact .inl lt
  · rcases stampCases u.bytes cold p j with stable|⟨y,g,rfl⟩
    · rw [stable tick,← eq] at edge
      exact (Nat.not_lt_of_ge low edge).elim
    rcases stampCases u.bytes cold p i with fixed|⟨x,f,rfl⟩
    · refine .inr ⟨fixed,eq,?_⟩
      rw [fixed startPlusOne,eq,depositStamp,depositStamp]
      exact Nat.lt_succ_self _
    rw [depositStamp,depositStamp] at eq
    have same := copyStartKey x.val y.val eq
    rw [depositStamp,depositStamp,same] at edge
    exact (Nat.lt_irrefl _ edge).elim
  have upper := maxEvent u cold p h j _ gt (fixedStart u cold p live)
  exact (Nat.not_lt_of_ge (Nat.le_trans upper low) edge).elim

theorem maxCompatible : Compatible u cold p (MaxWindow u cold p) := by
  intro a ma b mb i j left right edge
  have low := stampStart u.bytes cold p b mb.lower j
  rcases maxSplit u cold p ma i j left edge with lt|⟨fixed,eq,_⟩
  · exact Nat.le_trans (maxEvent u cold p mb i _ lt (fixedStart u cold p right)) low
  rw [fixed b,eq]
  exact low

/-- One explicit relation for both inclusive and strict windows.
The definition has no quantifier over possible clocks. -/
def twoOrder (i j : Event p) :=
  links u cold p i j ∨ active base i ∧ active base j ∧
    (stamp earlyS i < stamp earlyS j ∨ stamp plusS i < stamp plusS j)

theorem twoEnvelope (C : (Issue v → Nat) → Prop)
    (sub : ∀ a, C a → MaxWindow u cold p a) (first : C Issue.start) (plus : C startPlusOne) :
    envelope u cold p C = twoOrder u cold p := by
  funext i j
  apply propext
  constructor
  · rintro (old|⟨a,mem,left,right,edge⟩)
    · exact .inl old
    refine .inr ⟨left,right,?_⟩
    rcases maxSplit u cold p (sub a mem) i j left edge with lt|⟨_,_,lt⟩
    · exact .inl lt
    exact .inr lt
  rintro (old|⟨left,right,lt|lt⟩)
  · exact .inl old
  · exact .inr ⟨Issue.start,first,left,right,lt⟩
  exact .inr ⟨startPlusOne,plus,left,right,lt⟩

theorem maxEnvelope :
    envelope u cold p (MaxWindow u cold p) = twoOrder u cold p :=
  twoEnvelope u cold p _ (fun _ h => h) (startStrict u cold p).1 (plusStrict u cold p).1

theorem strictEnvelope :
    envelope u cold p (MaxStrict u cold p) = twoOrder u cold p :=
  twoEnvelope u cold p _ (fun _ h => h.1) (startStrict u cold p) (plusStrict u cold p)

theorem maxWorks : Works u cold p (MaxWindow u cold p) (twoOrder u cold p) := by
  rw [← maxEnvelope u cold p]
  exact envelopeWorks u cold p _ (fun _ h => maxRead u cold p h) (maxCompatible u cold p)

theorem sameMaxOrder (R : Event p → Event p → Prop) :
    Works u cold p (MaxWindow u cold p) R ↔ Works u cold p (MaxStrict u cold p) R := by
  rw [envelope_iff,envelope_iff,maxEnvelope,strictEnvelope]

theorem maxStrictWorks : Works u cold p (MaxStrict u cold p) (twoOrder u cold p) :=
  (sameMaxOrder u cold p _).mp (maxWorks u cold p)

#assert_proof_axioms plusDelay
#assert_proof_axioms startStrict
#assert_proof_axioms plusStrict
#assert_proof_axioms maxFixed
#assert_proof_axioms maxRead
#assert_proof_axioms maxEvent
#assert_proof_axioms maxSplit
#assert_proof_axioms maxCompatible
#assert_proof_axioms twoEnvelope
#assert_proof_axioms maxEnvelope
#assert_proof_axioms strictEnvelope
#assert_proof_axioms maxWorks
#assert_proof_axioms sameMaxOrder
#assert_proof_axioms maxStrictWorks
#print axioms maxWorks
#print axioms sameMaxOrder
end Q1.Progress.Output.Dispatch.Late.Night.AM
