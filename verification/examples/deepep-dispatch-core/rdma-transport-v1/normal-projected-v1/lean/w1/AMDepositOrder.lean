import AMCellIncomparable
import AMRobustTest

/-! Compare the canonical order on the actual peer stores with three
families of stream clocks. All fields of one issue move together.
The device-graph cause is strict, the calendar comparison is weak. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F Use)
open _root_.W2.Stream (Posting Ended deposit)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}

section Physical
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done

theorem slotCause_iff (a : Visit v d n) (b : Visit v d' n) (s t : Use) :
    (model0).source.g.x.cause (((model0).source.m d).writer a.row (.slot s))
      (((model0).source.m d').writer b.row (.slot t)) ↔ a.issue.start < b.issue.start := by
  apply (cellCause_iff u fit h done
    ((EveningC.Reference.mapping v d n).writer a.row (.slot s))
    ((EveningC.Reference.mapping v d' n).writer b.row (.slot t))).trans
  change EveningC.SerialCut.lt
    (EveningC.Reference.time h.cold ((EveningC.Reference.mapping v d n).writer a.row (.slot s)))
    (EveningC.Reference.time h.cold ((EveningC.Reference.mapping v d' n).writer b.row (.slot t))) ↔ _
  rw [EveningC.Reference.writeTime,EveningC.Reference.writeTime,a.started,b.started]
  change EveningC.SerialCut.lt (2*(EveningC.Reference.clock h.cold a.row).copy,5)
    (2*(EveningC.Reference.clock h.cold b.row).copy,5) ↔ _
  rw [EveningC.Reference.ofLine (cold := h.cold) a.line,
    EveningC.Reference.ofLine (cold := h.cold) b.line]
  unfold EveningC.SerialCut.lt
  omega

theorem depositSends_iff (p : Posting v) (x y : Ended v) (f g : F) :
    Sends p (model0).source (deposit p (p.done x) f) (deposit p (p.done y) g) ↔
      x.issue.start < y.issue.start := by
  obtain ⟨a,ha⟩ := ended h.cold done x
  obtain ⟨b,hb⟩ := ended h.cold done y
  obtain ⟨s,rfl⟩ := Cross.fields f
  obtain ⟨t,rfl⟩ := Cross.fields g
  rw [← ha,← hb]
  let left : Port v n := ⟨_,a,.data (.slot s)⟩
  let right : Port v n := ⟨_,b,.data (.slot t)⟩
  have fx := canonicalFixed u fit h done p
  have iff := slotCause_iff u fit h done a b s t
  constructor
  · rintro ⟨i,j,l,r,edge⟩
    have ai := (fx.exactPair _ _ _ _ l (.wr left)).mp rfl
    have bj := (fx.exactPair _ _ _ _ r (.wr right)).mp rfl
    rw [ai,bj] at edge
    exact iff.mp edge
  intro lt
  exact ⟨_,_,.wr left,.wr right,iff.mpr lt⟩
end Physical

section Logical
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (x y : Ended v) (f g : F)
local notation "src0" => deposit p (p.done x) f
local notation "dst0" => deposit p (p.done y) g

theorem depositBound_iff {C : (_root_.W2.Stream.Issue v → Nat) → Prop}
    {bound : Ended v → Nat} (lim : PairLimits p C (EndsBy p bound)) :
    RobustFor u cold p C src0 dst0 ↔ x = y ∨ bound x ≤ y.issue.start := by
  rw [coordDeposit_iff u cold p lim,depositStamp]
  constructor
  · rintro (same|⟨e,key,hi⟩)
    · apply Or.inl
      apply Classical.byContradiction
      intro ne
      have diff : p.done y ≠ p.done x := fun eq => ne (x.key y (congrArg Subtype.val eq.symm))
      exact otherGroup p diff g same
    have id := e.key x key
    rw [id] at hi
    exact .inr hi
  rintro (rfl|hi)
  · exact .inl ⟨g,rfl⟩
  exact .inr ⟨x,rfl,hi⟩

theorem depositRead_iff :
    Robust u cold p src0 dst0 ↔ x = y ∨ x.last ≤ y.issue.start :=
  depositBound_iff u cold p x y f g (readPair p)

theorem depositDelay_iff :
    StrictRobust u cold p src0 dst0 ↔ x = y ∨ x.last-1 ≤ y.issue.start :=
  depositBound_iff u cold p x y f g (delayPair p)

theorem depositMax_iff :
    MaxRobust u cold p src0 dst0 ↔ x.issue.start ≤ y.issue.start := by
  rw [maxRobustTwo_iff u cold p _ _ (depositActive u.bytes cold p (p.done y) g)]
  simp only [depositStamp,startPlusOne]
  exact ⟨And.left,fun h => ⟨h,Nat.succ_le_succ h⟩⟩

theorem depositMaxStrict_iff :
    MaxStrictRobust u cold p src0 dst0 ↔ x.issue.start ≤ y.issue.start := by
  have live := depositActive u.bytes cold p (p.done y) g
  rw [maxStrictRobustTwo_iff u cold p _ _ live,← maxRobustTwo_iff u cold p _ _ live]
  exact depositMax_iff u cold p x y f g
end Logical

#assert_proof_axioms slotCause_iff
#assert_proof_axioms depositSends_iff
#assert_proof_axioms depositBound_iff
#assert_proof_axioms depositRead_iff
#assert_proof_axioms depositDelay_iff
#assert_proof_axioms depositMax_iff
#assert_proof_axioms depositMaxStrict_iff
#print axioms depositSends_iff
#print axioms depositRead_iff
#print axioms depositMax_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
