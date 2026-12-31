import DReadback
import DHostGap

namespace Q1.Progress.Output.Dispatch.Capture
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {g : Graph}
  {p : Safe.Plan} (z : Capture g p) (aligned : ∀ r, Bridge.Aligned v n d p r)
include aligned

theorem old (x : Direct.Row v d n) (f : F) :
    ∃ w, DHost.Gap.Alternative g.p (z.map v n d) x f w := by
  obtain ⟨j,_,eq⟩ := locate aligned x
  obtain ⟨address,store,_⟩ := z.locations (x := x) eq f
  obtain ⟨w,wr,loc,ne⟩ := z.alternative j f
  exact ⟨w,wr,loc.trans address.symm,fun h => ne (h.trans store)⟩

theorem stale (x : Direct.Row v d n) (f : F) (off : DHost.Gap.Drop) :
    ∃ w, DHost.Gap.Failure off g.p g.x (z.map v n d) x f w := by
  obtain ⟨w,alt⟩ := z.old aligned x f
  exact ⟨w,DHost.Gap.failure off (z.inventory aligned) alt⟩

#assert_proof_axioms old
#assert_proof_axioms stale
#print axioms stale
end Q1.Progress.Output.Dispatch.Capture
