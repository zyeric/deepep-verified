import EVEffective

/-! A single-call interface. Safety and admissible one-step progress
do not need a fairness premise or an output witness. The actual-run
arrow is evaluated on the same incoming trace, including failed choices. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B)

structure OpenCall (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  safety : Safety u v cold
  prefixes : OpenRun u v cold
  guard : ∀ n, Checked v n ↔ Provider v n
  rawEnabled : ∀ n c, Unfinished v n c → ∃ k, Enabled v n c k
  step : ∀ n c, Checked v n ∧ Unfinished v n c ↔ ∃ w, Move v w n c ∧ Checked w (n+1)
  maximal : ∀ n, Checked v n → (MaximalAt v n ↔ v.Finished n)

include cold in
theorem openCall : OpenCall u v cold :=
  ⟨safety u cold,openRun u cold,checked_iff cold,fun _ _ => enabledOfUnfinished,
    immediate_iff cold,fun _ => maximal_iff cold⟩

def Timeline (v : Pair.Trace B) (m : Nat) :=
  Arrived u fit v m ∧ (∀ j, Arrived u fit v j → j = m) ∧
    ∀ n, Checked v n ∧
      (v.Finished n ↔ m ≤ n) ∧
      (Online.packed v n = (m,.accepted) ↔ m ≤ n) ∧
      (MaximalAt v n ↔ m ≤ n) ∧
      ((∃ i, Next v n i) ↔ n < m) ∧
      (n < m → ∃ i, Next v n i ∧ i < m ∧ ∀ j, FirstChange (pairCut v) n j → j = i)

include cold in
theorem timeline (retry : RetryService v) (stable : SettledSamples v)
    (legal : ReadsLegal v) : ∃ m, Timeline u fit v m := by
  obtain ⟨m,arrived,unique,status⟩ := actual u fit cold retry stable legal
  refine ⟨m,arrived,unique,?_⟩
  intro n
  have check := (checked_iff cold n).mpr (arrived.progress.readings n)
  exact ⟨check,(status n).1,(status n).2,(maximal_iff cold check).trans (status n).1,
    next_iff arrived.progress n,(boundary_iff arrived.progress n).mp⟩

include cold in
theorem timeline_iff (m : Nat) : Timeline u fit v m ↔ Arrived u fit v m := by
  refine ⟨And.left,fun a => ?_⟩
  have prog := a.progress
  obtain ⟨j,b⟩ := timeline u fit cold prog.service prog.settling ((prefixes_iff cold).mpr prog.readings)
  exact b.2.1 m a ▸ b

structure SingleCall (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  unconditional : OpenCall u v cold
  extend : ∀ n, Checked v n ↔ ∃ w m, Viability.PairedSame v w n ∧ Arrived u fit w m
  move : ∀ n c, Checked v n ∧ Unfinished v n c ↔
    ∃ w m i, Move v w n c ∧ Arrived u fit w m ∧
      FirstChange (w.channel c).cut n i ∧ i < m ∧ Native.Joint.Advance w c i
  maximal : ∀ n, Checked v n ∧ MaximalAt v n ↔ ∃ m, m ≤ n ∧ Arrived u fit v m
  scheduled : RetryService v → SettledSamples v → ReadsLegal v → ∃ m, Timeline u fit v m
  exact : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Timeline u fit v m
  same : ∀ m, Timeline u fit v m ↔ Financed u fit v m

include cold in
theorem single : SingleCall u fit v cold :=
  ⟨openCall u cold,prefix_iff u fit cold,step_iff u fit cold,maximalResult u fit cold,
    timeline u fit cold,(schedule_iff u fit cold).trans
      (exists_congr fun m => (timeline_iff u fit cold m).symm),
    fun m => (timeline_iff u fit cold m).trans (arrived_iff u fit m)⟩

theorem endToEnd :
    (∀ v : Pair.Trace B, ∀ cold : v.state 0 = Pair.initial B, OpenCall u v cold) ∧
    (Within B ↔ HasPlans u) ∧
    (Within B ↔ ∀ d r, hits B d r 0 + hits B d r 1 ≤ 44739242) ∧
    ∀ size : Within B,
      (∃ m, Timeline u size.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ v : Pair.Trace B, ∀ cold : v.state 0 = Pair.initial B, SingleCall u size.fits v cold) ∧
      ∀ f : Nat → Choice,
        (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
          ∃ m, Timeline u size.fits (play B f) m) := by
  have seed := endToEndFinanced u
  refine ⟨fun _ init => openCall u init,seed.2.1,within_masks B,?_⟩
  intro size
  obtain ⟨⟨m,fin⟩,_,_⟩ := seed.2.2 size
  have init := (Q1.Progress.Evening.actual B 0).cold
  refine ⟨⟨m,((single u size.fits init).same m).mpr fin⟩,fun _ h => single u size.fits h,?_⟩
  intro f
  have tested : Accepted B f ↔ ReadsLegal (play B f) := accepted_iff (v := play B f) rfl
  rw [tested]
  exact (single (v := play B f) u size.fits rfl).exact

#assert_proof_axioms openCall
#assert_proof_axioms timeline
#assert_proof_axioms timeline_iff
#assert_proof_axioms single
#assert_proof_axioms endToEnd
#print axioms endToEnd
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
