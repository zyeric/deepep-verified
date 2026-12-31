import ODRFExpiry
import LWFairness

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead monotone)
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}

theorem RetireSources.settled (h : RetireSources v X) (s : Stream v X) :
    SettledSamples v :=
  settledOfVisible (h.visible s)

theorem retireSources_iff (s : Stream v X) : RetireSources v X ↔ SettledSamples v := by
  refine ⟨fun h => h.settled s,?_⟩
  intro settled c w l j p older wr
  obtain ⟨n,tail⟩ := visibleOfNoStale settled.noStale c w l
    ((v.channel c).settles.of_eq (fun _ _ eq => congrArg (fun q => w.value q) eq))
  refine ⟨max n p,?_⟩
  intro i ge ask hit
  obtain ⟨k,born,rf,_⟩ := s.version (c := c) ask
  have same := congrArg Pulse.clock (rf.symm.trans hit)
  change k = j at same
  subst k
  have current := tail i (Nat.le_trans (Nat.le_max_left _ _) ge) ask
  have before : p ≤ i := Nat.le_trans (Nat.le_max_right _ _) ge
  exact Nat.not_lt_of_ge (Nat.le_trans (Q1.Progress.Evening.monotone (v.channel c) w before)
    (Nat.le_of_eq (born.value.trans current).symm)) (wr.2 j older)

#assert_proof_axioms RetireSources.settled
#assert_proof_axioms retireSources_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
