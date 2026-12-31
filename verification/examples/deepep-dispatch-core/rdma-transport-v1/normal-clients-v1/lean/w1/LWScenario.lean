import LWFairness

/-! All four omission tests in this family use one fixed launch.
Source 0 sends seven original tokens to domain 0, reader 1. Its two
channels contain two and five routed tokens. Domain 1 is empty but
still needs an aligned exit vote. -/
namespace Q1.Progress.Output.Dispatch.Late.Independent
open CommVerify.DeepEP.Normal
open N9.CoordinatorWindow.Projected (activeLane)
open CreditBridge.Lift
open Q1.Progress.Evening (AtRead Backed)
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def B : Launch where
  length s := if s = 0 then 7 else 0
  cut _ := 2
  mask _ d _ := if d = 0 then 2 else 0

abbrev payload := DLayout.seed B

theorem fits (d : D) : Output.Evening.Fits B d := enough (B := B) (by decide +kernel) d

theorem routed : payload.Routed := by
  apply DLayout.seedRouted
  intro s t _
  change (DLayout.ranksOf (fun d : D => if d = 0 then 2 else 0)).length ≤ 4
  decide +kernel

theorem shape :
    B.length 0 = 7 ∧ B.length 1 = 0 ∧ B.split 0 = 2 ∧
    (B.slice 0).total 0 0 = 2 ∧ (B.slice 1).total 0 0 = 5 ∧
    wants B 0 1 0 1 ∧ wants B 0 1 0 6 ∧ ¬ wants B 1 1 0 6 := by
  unfold wants
  decide +kernel

variable {v : Pair.Trace B} {i j x n : Nat} {c d : D} {l : L} {w : Word}

def Origins (v : Pair.Trace B) := ∀ i c w l x j, ¬ Jumped v i c w l x j
def Votes (v : Pair.Trace B) := ∀ i c d, ¬ LastVote v i c d

theorem legal_iff (v : Pair.Trace B) : ReadsLegal v ↔ Origins v ∧ Votes v := by
  constructor
  · exact fun h => ⟨fun i c w l x j g => h i (.inl ⟨c,w,l,x,j,g⟩),
      fun i c d g => h i (.inr ⟨c,d,g⟩)⟩
  rintro ⟨orig,votes⟩ i (⟨c,w,l,x,j,g⟩ | ⟨c,d,g⟩)
  · exact orig i c w l x j g
  exact votes i c d g

theorem origins_iff (cold : v.state 0 = Pair.initial B) : Origins v ↔ ∀ n, Backed v n := by
  constructor
  · intro safe n c i _ w l ask
    apply Classical.byContradiction
    intro no
    obtain ⟨j,g⟩ := (Q1.Progress.Evening.Interval.absent_iff
      (Native.coldChannel v cold c) i w l).mp no
    obtain ⟨x,h⟩ := jumped_at (v := v) (c := c) ask g
    exact safe i c w l x j h
  intro all i c w l x j h
  exact (Q1.Progress.Evening.Interval.absent_iff (Native.coldChannel v cold c) i w l).mpr
    ⟨j,h.skipped⟩ (all (i+1) c i (Nat.lt_succ_self _) w l h.1.ask)

theorem votesOfFlags (cold : v.state 0 = Pair.initial B)
    (noFlag : ∀ i c d r l x, ¬ Proposed v i c (.retired d r) l x) : Votes v := by
  have eq (i c d r l) :
      (v.channel c).values i (.retired d r) l =
        (Word.retired d r).value ((v.channel c).cut i) := by
    by_cases ask : AtRead (v.channel c) i (.retired d r) l
    · apply Classical.byContradiction
      intro ne
      obtain ⟨x,p,_⟩ := explicitStale (v := v) (c := c) ask ne
      exact noFlag i c d r l x p
    exact Q1.Progress.Evening.unused ask
  intro i c d bad
  apply (lastVote_iff.mp bad).2.2.2
  apply Together.compatible
  apply together _ _ (congrFun cold c)
  intro _ _ _ _ _ _
  simp only [scanRead,eq]

def trial (f : Nat → Attempt) (n : Nat) :=
  Native.extend B (Native.tape (fun i => ⟨0,f i⟩) n)

theorem head (f : Nat → Attempt) (lt : i < n) : (trial f n).offer i = ⟨0,f i⟩ :=
  ((Viability.retainedAt (n := n) (fun t => Choice.mk 0 (f t)) (trial f n).offer []
    (Pair.choose B) (by rw [List.append_nil]; rfl)).1 i lt).symm

theorem tail (f : Nat → Attempt) (le : n ≤ i) : (trial f n).offer i = Pair.choose B i :=
  Native.past (Native.tape (fun t => Choice.mk 0 (f t)) n) (Pair.choose B)
    (i := i) (by rw [Native.tape_length]; exact le)

theorem observe (f : Nat → Attempt) (n : Nat) :
    Same (driveRun (a := B.slice 0) .initial f) ((trial f n).channel 0) n := by
  refine ⟨rfl,?_⟩
  intro i lt
  change f i = ((trial f n).offer i).atChannel 0
  rw [head f lt]
  rfl

theorem requested {f : Nat → Attempt} (p : Proposed (trial f n) i c w l x) :
    i < n ∧ c = 0 ∧ (f i).sample l = some x := by
  have lt : i < n := by
    apply Nat.lt_of_not_ge
    intro later
    have sample := p.2.1
    rw [tail f later] at sample
    have wrong : (none : Option Nat) = some x := sample
    contradiction
  have home := p.1
  have sample := p.2.1
  rw [head f lt] at home sample
  exact ⟨lt,home.symm,sample⟩

/-- The active two-token channel is exactly the archived gap input.
No equality is claimed for the other channel or the full launch. -/
theorem identical : B.slice 0 = Gap.input := by
  have split : B.split = Gap.launch.split := by
    funext s
    rcases two s with rfl | rfl <;> rfl
  unfold Gap.input Launch.slice
  rw [split]
  rfl

abbrev mark := Word.report 0 0 0
def hole := trial (Gap.choose 1) 19

theorem localGap (a : Input) (ha : a = Gap.input) :
    let u := driveRun (a := a) .initial (Gap.choose 1)
    mark.value (u.cut 16) = 0 ∧ mark.value (u.cut 17) = 2 ∧ mark.value (u.cut 18) = 2 ∧
      (u.state 18).asks a (activeLane 0) (.scan 0) = some mark := by
  subst a
  obtain ⟨_,_,_,_,_,_,_,lo,hi,at18,ask,_⟩ := Gap.histories
  exact ⟨lo,hi,at18,ask⟩

theorem jumped : Jumped hole 18 0 mark (activeLane 0) 1 16 := by
  have kept := observe (Gap.choose 1) 19
  obtain ⟨lo,hi,level,ask⟩ := localGap _ identical
  have offer : hole.offer 18 =
      ⟨0,⟨.scan 0,fun l => if l = activeLane 0 then some 1 else none⟩⟩ :=
    head (Gap.choose 1) (by decide : 18 < 19)
  have p : Proposed hole 18 0 mark (activeLane 0) 1 := by
    refine ⟨by simp [offer],by simp [offer],?_⟩
    rw [offer]
    change (((trial (Gap.choose 1) 19).channel 0).state 18).asks (B.slice 0)
      (activeLane 0) (.scan 0) = some mark
    rw [← kept.state (by decide : 18 ≤ 19)]
    exact ask
  have clip : clipped hole 18 0 mark 1 = 1 := by
    rw [clipped,offer]
    have at18 : mark.value ((hole.channel 0).cut 18) = 2 := by
      unfold hole Run.cut
      rw [← kept.state (by decide : 18 ≤ 19)]
      exact level
    rw [at18]
    rfl
  refine ⟨p,by decide,congrArg Choice.channel (head (Gap.choose 1) (by decide : 16 < 19)),?_⟩
  rw [clip]
  change mark.value ((hole.channel 0).cut 16) < 1 ∧ 1 < mark.value ((hole.channel 0).cut 17)
  unfold hole Run.cut
  rw [← kept.state (by decide : 16 ≤ 19),← kept.state (by decide : 17 ≤ 19)]
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq lo) (by decide : 0 < 1),Nat.lt_of_lt_of_eq (by decide : 1 < 2) hi.symm⟩

theorem aligned : Votes hole := by
  apply votesOfFlags rfl
  intro i c d r l x p
  obtain ⟨_,rfl,sample⟩ := requested (f := Gap.choose 1) (n := 19) p
  have hi : i = 18 := by
    apply Classical.byContradiction
    intro ne
    simp [Gap.choose,ne,fresh] at sample
  subst i
  have lane : l = activeLane 0 := by
    apply Classical.byContradiction
    intro ne
    simp [Gap.choose,ne] at sample
  subst l
  have wrong : Word.retired d r = Word.report 0 0 0 :=
    Option.some.inj (p.2.2.symm.trans jumped.1.2.2)
  contradiction

def divergent (i : Nat) : Attempt :=
  if h : i < 8 then fresh (.run 1 ⟨i,h⟩)
  else ⟨.scan 1,fun l => if i = 8 ∧ l = 30 then some 0 else none⟩

def split := trial divergent 23

theorem backed : Origins split := by
  intro i c w l x j h
  obtain ⟨lt,_,sample⟩ := requested (f := divergent) (n := 23) h.1
  by_cases small : i < 8
  · simp [divergent,small,fresh] at sample
  rw [divergent,dite_eq_right small] at sample
  change (if i = 8 ∧ l = 30 then some 0 else none) = some x at sample
  have zero : x = 0 := by split at sample <;> first | exact (Option.some.inj sample).symm | contradiction
  have site : (split.offer i).offer.site = .scan 1 := by
    unfold split
    rw [head divergent lt]
    simp [divergent,small]
  have effective : clipped split i c w x = 0 := by
    rw [clipped,site,zero]
    cases w <;> simp [Q1.Progress.Evening.Interval.clip,Q1.Progress.Evening.Interval.floorAt]
  have low := h.2.2.2.1
  rw [effective] at low
  exact Nat.not_lt_zero _ low

theorem row :
    let u := driveRun (a := B.slice 0) .initial divergent
    Q1.Progress.Evening.Monitor.LastSplit 1 (.scan 1)
      ((u.state 22).scan 1) ((u.state 23).scan 1) := by
  decide +kernel

theorem divided : LastVote split 22 0 1 := by
  have kept := observe divergent 23
  have site : split.offer 22 = ⟨0,fresh (.scan 1)⟩ :=
    head divergent (by decide : 22 < 23)
  refine ⟨congrArg Choice.channel site,?_⟩
  rw [site]
  change Q1.Progress.Evening.Monitor.LastSplit 1 (.scan 1)
    ((((trial divergent 23).channel 0).state 22).scan 1)
    ((((trial divergent 23).channel 0).state 23).scan 1)
  rw [← kept.state (by decide : 22 ≤ 23),← kept.state (Nat.le_refl _)]
  exact row

#assert_proof_axioms fits
#assert_proof_axioms routed
#assert_proof_axioms shape
#assert_proof_axioms legal_iff
#assert_proof_axioms origins_iff
#assert_proof_axioms votesOfFlags
#assert_proof_axioms head
#assert_proof_axioms tail
#assert_proof_axioms observe
#assert_proof_axioms requested
#assert_proof_axioms identical
#assert_proof_axioms localGap
#assert_proof_axioms jumped
#assert_proof_axioms aligned
#assert_proof_axioms backed
#assert_proof_axioms row
#assert_proof_axioms divided
#print axioms jumped
#print axioms divided
end Q1.Progress.Output.Dispatch.Late.Independent
