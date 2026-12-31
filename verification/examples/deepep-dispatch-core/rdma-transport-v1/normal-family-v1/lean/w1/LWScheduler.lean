import DStrong

/-! A test on the given raw choices. At each tick only the selected
channel can issue requests. Check explicit candidates after acquire
clipping, and check the last flag decision on that channel's actual
post-state. No successful continuation, device graph or completion
is a premise of the forward direction. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead Origin FullStep Provider)
open Q1.Progress.Evening.Interval (clip floorAt Skipped)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

variable {B : Launch} {v z : Pair.Trace B} {i j n x : Nat} {c d : D} {w : Word} {l : L}

/-- Only effective requests with an explicit candidate need checking.
An unrequested lane can carry an arbitrary original sample. -/
def Proposed (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) (l : L) (x : Nat) :=
  (v.offer i).channel = c ∧ (v.offer i).offer.sample l = some x ∧
    (v.state i c).asks (B.slice c) l (v.offer i).offer.site = some w

def clipped (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) (x : Nat) :=
  clip (w.value ((v.channel c).cut i))
    (floorAt (v.state i c) (v.offer i).offer.site w) (some x)

/-- The clipped value is strictly inside a jump of the *same* word
on the *same* channel. The jump occurred in an earlier raw tick. -/
def Jumped (v : Pair.Trace B) (i : Nat) (c : D) (w : Word) (l : L) (x j : Nat) :=
  Proposed v i c w l x ∧ j < i ∧ (v.offer j).channel = c ∧
    w.value ((v.channel c).cut j) < clipped v i c w x ∧
    clipped v i c w x < w.value ((v.channel c).cut (j+1))

/-- A scan moving from phase 14 to 15 must leave aligned pending votes.
Disagreements that can still be repaired have no blanket veto. -/
def LastVote (v : Pair.Trace B) (i : Nat) (c d : D) :=
  (v.offer i).channel = c ∧ Q1.Progress.Evening.Monitor.LastSplit d
    (v.offer i).offer.site ((v.state i c).scan d) ((v.state (i+1) c).scan d)

def Fault (v : Pair.Trace B) (i : Nat) :=
  (∃ c w l x j, Jumped v i c w l x j) ∨ ∃ c d, LastVote v i c d

def ReadsLegal (v : Pair.Trace B) := ∀ i, ¬ Fault v i

theorem chosenOffer (here : (v.offer i).channel = c) :
    (v.channel c).offer i = (v.offer i).offer := by
  change (v.offer i).atChannel c = _
  rw [Choice.atChannel,ite_eq_left here]

theorem chooseBusy (busy : (v.channel c).site i ≠ .idle) : (v.offer i).channel = c := by
  apply Classical.byContradiction
  intro away
  apply busy
  change ((v.offer i).atChannel c).site = _
  simp [Choice.atChannel,away,fresh]

theorem chooseRead (ask : AtRead (v.channel c) i w l) : (v.offer i).channel = c := by
  apply chooseBusy
  intro quiet
  simp [AtRead,quiet,World.asks] at ask

theorem Proposed.ask (p : Proposed v i c w l x) : AtRead (v.channel c) i w l := by
  rw [AtRead,Run.site,chosenOffer p.1]
  exact p.2.2

theorem Proposed.value (p : Proposed v i c w l x) :
    (v.channel c).values i w l = clipped v i c w x := by
  rw [Q1.Progress.Evening.Interval.value p.ask,Run.site,chosenOffer p.1,p.2.1,clipped]
  rfl

theorem Jumped.skipped (g : Jumped v i c w l x j) : Skipped (v.channel c) i w l j :=
  ⟨g.2.1,by rw [g.1.value]; exact g.2.2.2⟩

theorem Jumped.unique (g : Jumped v i c w l x j) {y k : Nat} (h : Jumped v i c w l y k) :
    x = y ∧ j = k :=
  ⟨Option.some.inj (g.1.2.1.symm.trans h.1.2.1),
    Q1.Progress.Evening.Interval.unique g.skipped h.skipped⟩

theorem jumped_at (ask : AtRead (v.channel c) i w l) (g : Skipped (v.channel c) i w l j) :
    ∃ x, Jumped v i c w l x j := by
  have here := chooseRead (v := v) (c := c) ask
  have there : (v.offer j).channel = c := by
    apply Classical.byContradiction
    intro off
    have eq : w.value ((v.channel c).cut (j+1)) = w.value ((v.channel c).cut j) :=
      congrArg (fun s : World => w.value (s.cut (B.slice c))) (Pair.isolated (v.step j) c off)
    exact Nat.ne_of_lt (Nat.lt_trans g.2.1 g.2.2) eq.symm
  cases raw : (v.offer i).offer.sample l with
  | none =>
    have empty : ((v.channel c).offer i).sample l = none := by rw [chosenOffer here,raw]
    have eq : (v.channel c).values i w l = w.value ((v.channel c).cut i) :=
      World.latestLane _ _ _ _ _ empty
    have hi := Q1.Progress.Evening.monotone (v.channel c) w (Nat.succ_le_of_lt g.1)
    rw [← eq] at hi
    exact False.elim (Nat.not_lt_of_ge hi g.2.2)
  | some x =>
    rw [AtRead,Run.site,chosenOffer here] at ask
    have p : Proposed v i c w l x := ⟨here,raw,ask⟩
    exact ⟨x,p,g.1,there,by rw [← p.value]; exact g.2⟩

theorem lastVote_iff :
    LastVote v i c d ↔ Viability.SplitAtLast (v.channel c) d i := by
  constructor
  · rintro ⟨here,bad⟩
    rw [Q1.Progress.Evening.Monitor.LastSplit,Viability.aligned_iff] at bad
    rw [Viability.SplitAtLast,Run.site,chosenOffer here]
    exact bad
  · intro bad
    have here : (v.offer i).channel = c := by
      apply chooseBusy
      rw [bad.1]
      intro eq
      contradiction
    refine ⟨here,?_⟩
    rw [Q1.Progress.Evening.Monitor.LastSplit,Viability.aligned_iff]
    rw [Viability.SplitAtLast,Run.site,chosenOffer here] at bad
    exact bad

theorem legalStep_iff (cold : v.state 0 = Pair.initial B) (i : Nat) :
    ¬ Fault v i ↔ FullStep v i := by
  constructor
  · intro ok c
    refine ⟨?_,fun d bad => ok (.inr ⟨c,d,lastVote_iff.mpr bad⟩)⟩
    intro w l ask
    apply Classical.byContradiction
    intro missing
    have no : ¬ Origin (v.channel c) i w l := missing
    obtain ⟨j,g⟩ := (Q1.Progress.Evening.Interval.absent_iff
      (Native.coldChannel v cold c) i w l).mp no
    obtain ⟨x,h⟩ := jumped_at (v := v) (c := c) ask g
    exact ok (.inl ⟨c,w,l,x,j,h⟩)
  · rintro accepted (⟨c,w,l,x,j,g⟩ | ⟨c,d,bad⟩)
    · have no := (Q1.Progress.Evening.Interval.absent_iff
        (Native.coldChannel v cold c) i w l).mpr ⟨j,g.skipped⟩
      exact no ((accepted c).1 w l g.1.ask)
    exact (accepted c).2 d (lastVote_iff.mp bad)

theorem prefixLegal_iff (cold : v.state 0 = Pair.initial B) (n : Nat) :
    (∀ i, i < n → ¬ Fault v i) ↔ Provider v n := by
  constructor
  · exact fun h => Q1.Progress.Evening.provide cold
      (fun i lt => (legalStep_iff cold i).mp (h i lt))
  intro p i lt
  exact (legalStep_iff cold i).mpr
    ((Q1.Progress.Evening.full_iff cold n).mpr ⟨p.accepted,p.words⟩ i lt)

theorem prefixes_iff (cold : v.state 0 = Pair.initial B) :
    ReadsLegal v ↔ ∀ n, Provider v n :=
  ⟨fun h n => (prefixLegal_iff cold n).mp (fun i _ => h i),
   fun h i => (prefixLegal_iff cold (i+1)).mpr (h _) i (Nat.lt_succ_self _)⟩

/-- A sticky strict alarm identifies the first raw violation. -/
theorem alarm_iff (cold : v.state 0 = Pair.initial B) (n i : Nat) :
    (Q1.Progress.Evening.Monitor.AllWords.atTime v n).strict = some i ↔
      i < n ∧ Provider v i ∧ Fault v i := by
  rw [Q1.Progress.Evening.Monitor.AllWords.full_first cold]
  constructor
  · rintro ⟨lt,h,bad⟩
    exact ⟨lt,Q1.Progress.Evening.provide cold h,
      Classical.byContradiction (fun ok => bad ((legalStep_iff cold i).mp ok))⟩
  · rintro ⟨lt,h,bad⟩
    exact ⟨lt,(Q1.Progress.Evening.full_iff cold i).mpr ⟨h.accepted,h.words⟩,
      fun ok => (legalStep_iff cold i).mpr ok bad⟩

/-- An offending tick excludes even a different continuation if it
retains all choices through that tick. This holds at every completion
cut, including a hypothetical earlier one, by terminal silence. -/
theorem noRetained (cold : v.state 0 = Pair.initial B) (bad : Fault v i)
    (same : Viability.PairedSame v z (i+1)) :
    ¬ ∃ k, z.Finished k ∧ Provider z k := by
  rintro ⟨k,done,p⟩
  have q : Provider z (i+1) :=
    Q1.Progress.Evening.provide p.cold (Closed.every p done.complete _)
  have back : Viability.PairedSame z v (i+1) :=
    ⟨same.1.symm,fun j lt => (same.2 j lt).symm⟩
  have take : Provider v (i+1) :=
    Q1.Progress.Evening.provide cold ((Q1.Progress.Evening.full_iff cold (i+1)).mpr
      ⟨(Q1.Progress.Evening.transfer cold same).mpr q.accepted,
        Q1.Progress.Evening.transport back q.words⟩)
  exact (prefixLegal_iff cold _).mpr take i (Nat.lt_succ_self _) bad

theorem terminal_iff (cold : v.state 0 = Pair.initial B) :
    (v.Fair ∧ ReadsLegal v) ↔ ∃ n, v.Finished n ∧ Provider v n := by
  constructor
  · rintro ⟨fair,legal⟩
    obtain ⟨n,done⟩ := v.actualFinish cold fair
    exact ⟨n,done,(prefixes_iff cold).mp legal n⟩
  · rintro ⟨n,done,p⟩
    exact ⟨terminalFair done.complete,(prefixes_iff cold).mpr
      (fun k => Q1.Progress.Evening.provide cold (Closed.every p done.complete k))⟩

/-- Exact applicability of D's strengthened reference construction on
the *supplied* execution. Necessity is relative to this contract, whose
conclusion retains an actual provider and a completed cut. -/
theorem dispatch_iff (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) :
    (v.Fair ∧ ReadsLegal v) ↔ Entrance.ReadyAt u fit v := by
  constructor
  · rintro ⟨fair,legal⟩
    exact Entrance.scheduled u fit cold fair ((prefixes_iff cold).mp legal)
  · rintro ⟨_,n,cut,_,_,_,_,_,p,_⟩
    exact (terminal_iff cold).mpr ⟨n,cut.done,p⟩

#assert_proof_axioms chosenOffer
#assert_proof_axioms chooseBusy
#assert_proof_axioms chooseRead
#assert_proof_axioms Proposed.ask
#assert_proof_axioms Proposed.value
#assert_proof_axioms Jumped.skipped
#assert_proof_axioms Jumped.unique
#assert_proof_axioms jumped_at
#assert_proof_axioms lastVote_iff
#assert_proof_axioms legalStep_iff
#assert_proof_axioms prefixLegal_iff
#assert_proof_axioms prefixes_iff
#assert_proof_axioms alarm_iff
#assert_proof_axioms noRetained
#assert_proof_axioms terminal_iff
#assert_proof_axioms dispatch_iff
#print axioms dispatch_iff
end Q1.Progress.Output.Dispatch.Late
