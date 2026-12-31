import LWScheduler

/-! Retirement probes observe one row word at all 32 lanes on a single
projected scan step. Sources, reports, and all other sites are unconstrained
by these probe contracts. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight

open N9.CoordinatorWindow.Projected (activeLane)
open Viability (Aligned blank)
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

variable {B : Launch} {v : Pair.Trace B} {a : Input} {u : Run a}
  {b : Scanner} {p : Ports} {o : ScanRead} {r : R} {d : D} {i : Nat}

def RetirementProbe (u : Run a) (d : D) (i : Nat) (r : R) : Prop :=
  u.site i = .scan d ∧ ((u.state i).scan d).exited = false ∧
    ((u.state i).scan d).flags = none ∧ ((u.state i).scan d).cursor = r.val

/-- Only an owner whose minimum is still missing can create the
one-sided blankness mismatch. The port guard gates the sampled bit. -/
def ProbeOwnerAgreement (b : Scanner) (p : Ports) (o : ScanRead) (r : R) : Prop :=
  ∀ s : S, b.sample (activeLane s) = none → (p r).retired = true →
    o.flag (activeLane s) r = true → ∀ l : L, o.flag l r = true

def ScanOwnerAgreement (v : Pair.Trace B) : Prop :=
  ∀ c d i r, RetirementProbe (v.channel c) d i r →
    ProbeOwnerAgreement (((v.channel c).state i).scan d)
      (((v.channel c).state i).ports d) (scanRead ((v.channel c).values i) d) r

def ScanVoteCoherence (v : Pair.Trace B) : Prop :=
  ∀ c d i r, RetirementProbe (v.channel c) d i r → ∀ l k : L,
    (scanRead ((v.channel c).values i) d).flag l r =
      (scanRead ((v.channel c).values i) d).flag k r

/-- All effective lane values can be explained by one cut of this
same channel and word. The cut may precede retirement. -/
def ScanVoteEpoch (v : Pair.Trace B) : Prop :=
  ∀ c d i r, RetirementProbe (v.channel c) d i r → ∃ t, t ≤ i ∧ ∀ l : L,
    (v.channel c).values i (.retired d r) l =
      (Word.retired d r).value ((v.channel c).cut t)

/-- Per-lane origin cuts can differ within a window on which the
retirement word is constant. Both endpoints are on the projected clock. -/
def ScanVoteWindow (v : Pair.Trace B) : Prop :=
  ∀ c d i r, RetirementProbe (v.channel c) d i r →
    ∃ lo hi, hi ≤ i ∧
      (Word.retired d r).value ((v.channel c).cut lo) =
        (Word.retired d r).value ((v.channel c).cut hi) ∧
      ∀ l : L, ∃ t, lo ≤ t ∧ t ≤ hi ∧
        (v.channel c).values i (.retired d r) l =
          (Word.retired d r).value ((v.channel c).cut t)

theorem RetirementProbe.ask (probe : RetirementProbe u d i r) (l : L) :
    Q1.Progress.Evening.AtRead u i (.retired d r) l := by
  obtain ⟨site,live,off,row⟩ := probe
  have bound : ((u.state i).scan d).cursor < 8 := by rw [row]; exact r.isLt
  have rowEq : (⟨((u.state i).scan d).cursor,bound⟩ : R) = r := Fin.ext row
  simp [Q1.Progress.Evening.AtRead,site,World.asks,live,bound,off,rowEq]

theorem epochOfWindow (window : ScanVoteWindow v) : ScanVoteEpoch v := by
  intro c d i r probe
  obtain ⟨lo,hi,past,still,all⟩ := window c d i r probe
  let w := Word.retired d r
  obtain ⟨t,lower,upper,_⟩ := all (activeLane 0)
  refine ⟨lo,Nat.le_trans lower (Nat.le_trans upper past),?_⟩
  intro l
  obtain ⟨j,later,earlier,read⟩ := all l
  have left := Q1.Progress.Evening.monotone (v.channel c) w later
  have right := Q1.Progress.Evening.monotone (v.channel c) w earlier
  have limits : w.value ((v.channel c).cut lo) = w.value ((v.channel c).cut hi) := still
  rw [← limits] at right
  exact read.trans (Nat.le_antisymm right left)

theorem coherenceOfEpoch (epoch : ScanVoteEpoch v) : ScanVoteCoherence v := by
  intro c d i r probe l k
  obtain ⟨t,_,common⟩ := epoch c d i r probe
  simp only [scanRead,common l,common k]

theorem retirementValueBound (u : Run a) (d : D) (r : R) (i : Nat) (l : L) :
    u.values i (.retired d r) l ≤ 1 := by
  have upper : (Word.retired d r).value (u.cut i) ≤ 1 := by
    change ((u.cut i).port d r).retired.toNat ≤ 1
    cases ((u.cut i).port d r).retired <;> decide
  exact Nat.le_trans (Q1.Progress.Evening.Interval.upper u i _ l) upper

/-- Every individual bit already has an origin under the permissive
cold model. The additional condition is a common origin value. -/
theorem retirementOrigin (cold : u.state 0 = World.initial a)
    (d : D) (r : R) (i : Nat) (l : L) :
    Q1.Progress.Evening.Origin u i (.retired d r) l := by
  by_cases clear : u.values i (.retired d r) l = 0
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [Run.cut,cold,Q1.Progress.Evening.Interval.zero,clear]
  refine ⟨i,Nat.le_refl _,?_⟩
  have low := Q1.Progress.Evening.Interval.upper u i (.retired d r) l
  have high : (Word.retired d r).value (u.cut i) ≤ 1 := by
    change ((u.cut i).port d r).retired.toNat ≤ 1
    cases ((u.cut i).port d r).retired <;> decide
  omega

theorem valueEqOfFlagEq (u : Run a) (d : D) (r : R) (i : Nat) (l k : L)
    (eq : (scanRead (u.values i) d).flag l r = (scanRead (u.values i) d).flag k r) :
    u.values i (.retired d r) l = u.values i (.retired d r) k := by
  have left := retirementValueBound u d r i l
  have right := retirementValueBound u d r i k
  by_cases zero : u.values i (.retired d r) l = 0
  · have kzero : u.values i (.retired d r) k = 0 := by
      by_cases nz : u.values i (.retired d r) k = 0
      · exact nz
      · simp [scanRead,zero,nz] at eq
    omega
  · have knz : u.values i (.retired d r) k ≠ 0 := by
      intro kz
      simp [scanRead,zero,kz] at eq
    omega

theorem epochOfCoherence (cold : v.state 0 = Pair.initial B)
    (coherent : ScanVoteCoherence v) : ScanVoteEpoch v := by
  intro c d i r probe
  obtain ⟨t,le,sample⟩ := retirementOrigin (u := v.channel c) (congrFun cold c) d r i (activeLane 0)
  refine ⟨t,le,?_⟩
  intro l
  exact (valueEqOfFlagEq (v.channel c) d r i l (activeLane 0)
    (coherent c d i r probe l (activeLane 0))).trans sample.symm

theorem epoch_iff_coherence (cold : v.state 0 = Pair.initial B) :
    ScanVoteEpoch v ↔ ScanVoteCoherence v :=
  ⟨coherenceOfEpoch,epochOfCoherence cold⟩

theorem ownerAgreementOfCoherence (coherent : ScanVoteCoherence v) : ScanOwnerAgreement v := by
  intro c d i r probe s _ _ owner l
  exact (coherent c d i r probe l (activeLane s)).trans owner

theorem blankObserve_iff (l : L) :
    blank (b.observe p o r) l = true ↔
      b.sample l = none ∧ o.flag l r = true ∧ (p r).retired = true := by
  constructor
  · intro hit
    obtain ⟨sample,flag⟩ := (Viability.blank_iff _ _).mp hit
    exact ⟨sample,(Bool.and_eq_true _ _).mp (flag _ rfl)⟩
  · rintro ⟨sample,flag,retired⟩
    apply (Viability.blank_iff _ _).mpr
    refine ⟨sample,?_⟩
    intro f eq
    have e : (fun k : L => o.flag k r && (p r).retired) = f := Option.some.inj eq
    rw [← e]
    exact (Bool.and_eq_true _ _).mpr ⟨flag,retired⟩

/-- Relative to an aligned pre-state with no cached flag, this is the
exact local preservation condition for a probe, in both directions. -/
theorem alignedObserve_iff (before : Aligned b) (off : b.flags = none) :
    Aligned (b.observe p o r) ↔ ProbeOwnerAgreement b p o r := by
  constructor
  · intro after s sample retired owns l
    have owner : blank (b.observe p o r) (activeLane s) = true :=
      (blankObserve_iff _).mpr ⟨sample,owns,retired⟩
    exact ((blankObserve_iff _).mp (after s owner l)).2.1
  · intro agrees s owner l
    obtain ⟨sample,owns,retired⟩ := (blankObserve_iff _).mp owner
    have prior : blank b (activeLane s) = true :=
      (Viability.blank_iff _ _).mpr ⟨sample,by simp [off]⟩
    have clear := ((Viability.blank_iff _ _).mp (before s prior l)).1
    exact (blankObserve_iff _).mpr ⟨clear,agrees s sample retired owns l,retired⟩

theorem alignedProbeStep_iff (actual : RetirementProbe u d i r)
    (before : Aligned ((u.state i).scan d)) :
    Aligned ((u.state (i+1)).scan d) ↔
      ProbeOwnerAgreement ((u.state i).scan d) ((u.state i).ports d)
        (scanRead (u.values i) d) r := by
  obtain ⟨site,live,off,row⟩ := actual
  have bound : ((u.state i).scan d).cursor < 8 := by rw [row]; exact r.isLt
  have rowEq : (⟨((u.state i).scan d).cursor,bound⟩ : R) = r := Fin.ext row
  rw [Extra.scanStep d i site]
  simpa [Scanner.tick,live,bound,off,rowEq] using
    (alignedObserve_iff (p := (u.state i).ports d) (o := scanRead (u.values i) d)
      (r := r) before off)

theorem alignedTick (before : Aligned b)
    (probe : b.exited = false → ∀ room : b.cursor < 8, b.flags = none →
      ProbeOwnerAgreement b p o ⟨b.cursor,room⟩) : Aligned (b.tick p o) := by
  cases live : b.exited with
  | true => simpa [Scanner.tick,live] using before
  | false =>
    by_cases room : b.cursor < 8
    · cases held : b.flags with
      | none =>
        simpa [Scanner.tick,live,room,held] using
          (alignedObserve_iff before held).mpr (probe live room held)
      | some f =>
        have same (l : L) : blank b l = blank (b.visit p o ⟨b.cursor,room⟩ f) l :=
          (Viability.blankVisit held p o ⟨b.cursor,room⟩ l).symm
        simpa [Scanner.tick,live,room,held] using Viability.alignedPast same before
    · have close : Aligned b.finish := by
        unfold Scanner.finish
        split
        · exact before
        · intro s _ l
          rfl
      simpa [Scanner.tick,live,room] using close

theorem alignedAt (cold : v.state 0 = Pair.initial B) (agrees : ScanOwnerAgreement v)
    (c d : D) (i : Nat) : Aligned (((v.channel c).state i).scan d) := by
  induction i with
  | zero =>
    have start : (v.channel c).state 0 = World.initial (B.slice c) := congrFun cold c
    rw [start]
    intro s _ l
    rfl
  | succ i ih =>
    by_cases hit : (v.channel c).site i = .scan d
    · rw [Extra.scanStep d i hit]
      apply alignedTick ih
      intro live room held
      exact agrees c d i ⟨_,room⟩ ⟨hit,live,held,rfl⟩
    · rw [Extra.scanFrame d i hit]
      exact ih

theorem noLastVoteOfOwnerAgreement (cold : v.state 0 = Pair.initial B)
    (agrees : ScanOwnerAgreement v) : ∀ i c d, ¬ LastVote v i c d := by
  intro i c d hit
  exact (lastVote_iff.mp hit).2.2.2 ((Viability.aligned_iff _).mp (alignedAt cold agrees c d (i+1)))

theorem noLastVoteOfCoherence (cold : v.state 0 = Pair.initial B)
    (coherent : ScanVoteCoherence v) : ∀ i c d, ¬ LastVote v i c d :=
  noLastVoteOfOwnerAgreement cold (ownerAgreementOfCoherence coherent)

theorem noLastVoteOfEpoch (cold : v.state 0 = Pair.initial B)
    (epoch : ScanVoteEpoch v) : ∀ i c d, ¬ LastVote v i c d :=
  noLastVoteOfCoherence cold (coherenceOfEpoch epoch)

#assert_proof_axioms RetirementProbe.ask
#assert_proof_axioms epochOfWindow
#assert_proof_axioms coherenceOfEpoch
#assert_proof_axioms retirementValueBound
#assert_proof_axioms retirementOrigin
#assert_proof_axioms valueEqOfFlagEq
#assert_proof_axioms epochOfCoherence
#assert_proof_axioms epoch_iff_coherence
#assert_proof_axioms ownerAgreementOfCoherence
#assert_proof_axioms blankObserve_iff
#assert_proof_axioms alignedObserve_iff
#assert_proof_axioms alignedProbeStep_iff
#assert_proof_axioms alignedTick
#assert_proof_axioms alignedAt
#assert_proof_axioms noLastVoteOfOwnerAgreement
#assert_proof_axioms noLastVoteOfCoherence
#assert_proof_axioms noLastVoteOfEpoch
#print axioms noLastVoteOfEpoch

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
