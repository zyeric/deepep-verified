import DJoint
import DReused

/-! One result carries all four reused-queue controls and eight concrete
source columns. The old users, grants, paths, fields and probes live on
the same already selected execution. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4100000
variable {n : Nat} (ready : Q1.Progress.Evening.Provider v n) (finish : v.Finished n)
    (a : Source v n input)

def Witness :=
  let b := channels input ready finish fits
  let size := rings input ready finish fits
  let cut := atCut ready.cold finish
  let g := Ordered.shell b (run b) size (standard b) (calls b) cut
  let z := Ordered.view b (run b) size (standard b) (calls b) cut a.g
  let o := Ordered.host b (run b) size (standard b) (calls b) cut a.g
  NonemptyCase ready finish a ∧
  (∀ d, Output.Evening.Original (b d)) ∧
  ∀ c d, ∃ s e w, ∃ col : Column n c d s e w,
    e.point.index = 9 ∧
    Reused c d a ⟨7,e,col.actual⟩ w ∧
    AtColumn z o (Collate.maps g a.g a.m) (Ordered.stage g a.g a.write)
      (Ordered.stage g a.g a.read) ⟨7,e,col.actual⟩ w

theorem strengthen (h : NonemptyCase ready finish a) : Witness ready finish a := by
  refine ⟨h,Entrance.origin input ready finish fits,?_⟩
  intro c d
  obtain ⟨s,e,w,col,last,_,_,hit⟩ := h.2.1.separated c d
  exact ⟨s,e,w,col,last,reused (atCut ready.cold finish) c d a ready col last,hit⟩

theorem dispatch :
    ∃ n, ∃ cut : Cut v n, Fixed v n ∧
      (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      ∃ h : Q1.Progress.Evening.Provider v n, ∃ a : Source v n input,
        Witness h cut.done a := by
  obtain ⟨n,cut,fixed,hist,h,a,ok⟩ := customer
  exact ⟨n,cut,fixed,hist,h,a,strengthen h cut.done a ok⟩

#assert_proof_axioms strengthen
#assert_proof_axioms dispatch
#print axioms dispatch
end Q1.Progress.Output.Dispatch.Wrap
