import EBWSpan
import EBWTrack
import EBWRoute

/-! Specialize to the very same pair projection and input packets.
A completed execution discharges the terminal condition of track.
All other prefix facts hold before any completeness or fairness claim. -/
namespace Q1.Progress.Output.Evening.Walk
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (Inputs)

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

theorem faithful (B : Launch) (c d : D) (r : R) :
    Faithful ((B.slice c).cfg d r) (Bridge.packets B d c) r := by
  refine ⟨by change 0 < 2; decide,?_,?_⟩
  · intro s
    simp [Bridge.packets,Input.total]
  · intro s i
    rw [Chain.takes,Inputs.routed,Input.logical]
    simp only [Chain.get,Bridge.packets,Inputs.mask,Input.cfg,Input.records,List.getElem?_map]
    cases ((B.slice c).tokens d s)[i]? <;> rfl

theorem spans (cold : v.state 0 = Pair.initial B) (c d r n) :
    Chain.spans (Bridge.packets B d c) r 2 0 (batches (v.channel c) d r n) = true :=
  legal (faithful B c d r) (u := v.channel c) (congrFun cold c) n

theorem track (cold : v.state 0 = Pair.initial B) (done : v.Finished n) (c d r s) :
    Chain.track s (Bridge.packets B d c s).length 0 0 (batches (v.channel c) d r n) = true := by
  rw [← (faithful B c d r).size s,Input.size]
  exact completeTrack (u := v.channel c) (congrFun cold c) (done.complete c) d r s

theorem validRoute (cold : v.state 0 = Pair.initial B) (done : v.Finished n) (c d r)
    (base : D → Nat)
    (space : base 0 + (Chain.selected (Bridge.packets B d c) r 0).length ≤ base 1) :
    (route (Bridge.packets B d c) r (batches (v.channel c) d r n) base).Valid :=
  ⟨enough (spans cold c d r n) (track cold done c d r) base,order B d c r,space⟩

#assert_proof_axioms spans
#assert_proof_axioms track
#assert_proof_axioms validRoute
#print axioms spans
#print axioms track
#print axioms validRoute
end Q1.Progress.Output.Evening.Walk
