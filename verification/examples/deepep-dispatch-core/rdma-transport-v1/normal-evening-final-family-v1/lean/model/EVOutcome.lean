import EVResolved

/-! A single raw call with all choices and observations on its own
run. The H,Y below are fixed before quantifying over any earlier
history, future work, reader, physical address or logical execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B)

def ResultAt (ok : Provider v m) (first : First v m) :=
  let z := W2.Rise.model input size ok first.1
  let a := W2.Full.Canon.cells input ok.cold m
  let x := Retag.layered size ok first.1 a
  ModelAt input size ok first.1 a x ∧ Retag.Relates size ok first.1 z x ∧ Retag.Transport z x ∧
    ∃ H Y, Resolved z (Posting.now v) H Y

structure Outcome (v : Pair.Trace B) (m : Nat) : Prop where
  timeline : Timeline input size v m
  result : ResultAt input size (timeline.1.progress.readings m) timeline.1.progress.first

theorem resultOfTimeline (win : Timeline input size v m) : Outcome input size v m := by
  obtain ⟨model,relates,transport,H,Y,g⟩ := win.1.result
  exact ⟨win,model,relates,transport,H,Y,resolve g⟩

theorem outcome_iff : Outcome input size v m ↔ Timeline input size v m :=
  ⟨Outcome.timeline,resultOfTimeline input size⟩

theorem outcomeOnly {j : Nat} (a : Outcome input size v m) (b : Outcome input size v j) :
    j = m := a.timeline.2.1 j b.timeline.1

include cold in
theorem finishAt (needed : ∀ j, Eight.Holds v j) :
    ∃ m, Outcome input size v m ∧ ∀ j, Outcome input size v j → j = m := by
  obtain ⟨m,line⟩ := (Eight.outcome input size cold).mp needed
  have a := resultOfTimeline input size line
  exact ⟨m,a,fun _ => outcomeOnly input size a⟩

include cold in
theorem admits (n : Nat) :
    Checked v n ↔ ∃ w m, Viability.PairedSame v w n ∧ Outcome input size w m := by
  rw [prefix_iff input size cold n]
  constructor
  · rintro ⟨w,j,same0,a⟩
    have init := (a.progress.readings j).cold
    exact ⟨w,j,same0,resultOfTimeline input size ((timeline_iff input size init j).mpr a)⟩
  rintro ⟨w,j,same0,a⟩
  exact ⟨w,j,same0,a.timeline.1⟩

include cold in
theorem canStep (n : Nat) (c : D) :
    Checked v n ∧ Unfinished v n c ↔
      ∃ w m, Move v w n c ∧ n < m ∧ Outcome input size w m := by
  constructor
  · intro can
    obtain ⟨w,j,l,move,win,hit,lt,_⟩ := (step_iff input size cold n c).mp can
    have init := (win.progress.readings j).cold
    exact ⟨w,j,move,Nat.lt_of_le_of_lt hit.1 lt,
      resultOfTimeline input size ((timeline_iff input size init j).mpr win)⟩
  rintro ⟨w,j,move,_,win⟩
  exact (immediate_iff cold n c).mpr ⟨w,move,(win.timeline.2.2 _).1⟩

structure Contract (v : Pair.Trace B) (init : v.state 0 = Pair.initial B) : Prop where
  call : SingleCall input size v init
  prefix0 : ∀ n, Checked v n ↔ ∃ w m, Viability.PairedSame v w n ∧ Outcome input size w m
  move : ∀ n c, Checked v n ∧ Unfinished v n c ↔
    ∃ w m, Move v w n c ∧ n < m ∧ Outcome input size w m
  attempt : (∀ j, Eight.Holds v j) → ∃ m, Outcome input size v m ∧
    ∀ j, Outcome input size v j → j = m
  duties : (∀ j, Eight.Holds v j) ↔ ∃ m, Outcome input size v m
  raw : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Outcome input size v m
  work : Transit.Scheduled v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Outcome input size v m
  fixed : ∀ m, Outcome input size v m ↔ Financed input size v m

include cold in
theorem contract : Contract input size v cold := by
  have single0 := single input size cold
  have a := single0.exact.trans (exists_congr fun m => (outcome_iff input size (m := m)).symm)
  exact ⟨single0,admits input size cold,canStep input size cold,finishAt input size cold,
    (Eight.parameters cold).trans a,a,(and_congr_left fun _ => Transit.services cold).trans a,
    fun j => (outcome_iff input size).trans (single0.same j)⟩

theorem result :
    (∀ v : Pair.Trace B, ∀ init : v.state 0 = Pair.initial B, OpenCall input v init) ∧
    (Within B ↔ HasPlans input) ∧
    (Within B ↔ ∀ d r, hits B d r 0 + hits B d r 1 ≤ 44739242) ∧
    ∀ cap : Within B,
      (∃ m, Outcome input cap.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ v : Pair.Trace B, ∀ init : v.state 0 = Pair.initial B, Contract input cap.fits v init) ∧
      ∀ f : Nat → Choice,
        (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
          ∃ m, Outcome input cap.fits (play B f) m) := by
  obtain ⟨opened,plans,masks,within⟩ := endToEnd input
  refine ⟨opened,plans,masks,?_⟩
  intro cap
  obtain ⟨⟨m,run⟩,_,raw⟩ := within cap
  exact ⟨⟨m,resultOfTimeline input cap.fits run⟩,fun _ init => contract input cap.fits init,
    fun f => (raw f).trans (exists_congr fun _ => (outcome_iff input cap.fits).symm)⟩

#assert_proof_axioms resultOfTimeline
#assert_proof_axioms outcome_iff
#assert_proof_axioms outcomeOnly
#assert_proof_axioms finishAt
#assert_proof_axioms admits
#assert_proof_axioms canStep
#assert_proof_axioms contract
#assert_proof_axioms result
#print axioms result
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
