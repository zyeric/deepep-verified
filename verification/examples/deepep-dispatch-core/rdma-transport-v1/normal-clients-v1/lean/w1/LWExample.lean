import LWScan
import LWIndependent

/-! A second, short, nonempty source tape. This is a client of the
generic checker. The live proof uses only the given tape and its
actual computed verdict, with no prescribed progress schedule. -/
namespace Q1.Progress.Output.Dispatch.Late.Probe
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def one : Launch where
  length s := if s = 0 then 1 else 0
  cut _ := 1
  mask _ d _ := if d = 0 then 1 else 0

def actions (c : D) (sites : List Site) : List Choice :=
  sites.map (fun k => ⟨c,fresh k⟩)

def closeDomain (d : D) : List Site :=
  (List.finRange 8).map (fun r => Site.run d r) ++ List.replicate 17 (.scan d)

def quick : List Choice :=
  actions 0 (Tapes.prep 0 ++ [.deliver 0 0] ++
    (List.finRange 8).flatMap (fun r => List.replicate 9 (.run 0 r)) ++
    [.waitCopy 0 0] ++ List.replicate 4 (.run 0 0) ++ [.receive 0 0,.finishRead 0 0] ++
    closeDomain 0 ++ closeDomain 1) ++
  actions 1 (closeDomain 0 ++ closeDomain 1)

def fast := Native.extend one quick
theorem fastFits : Within one := within_total (by decide +kernel)
theorem sample :
    wants one 0 0 0 0 ∧ (DLayout.seed one).Routed ∧
    ∀ fuel, Online.Decision (DLayout.seed one) fastFits.fits fast fuel (Online.scan fast fuel) := by
  refine ⟨by unfold wants; decide +kernel,?_,(Online.verified (DLayout.seed one) fastFits).2.1 fast rfl |>.2⟩
  apply DLayout.seedRouted
  intro s t _
  change (DLayout.ranksOf (fun d : D => if d = 0 then 1 else 0)).length ≤ 4
  decide +kernel

theorem current (n : Nat) : Q1.Progress.Evening.Current fast n := by
  have freshAt (c : D) (xs : List Site) (a : Choice) (ha : a ∈ actions c xs) (l : L) :
      a.offer.sample l = none := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    rfl
  have raw (i : Nat) (l : L) : (fast.offer i).offer.sample l = none := by
    change (Native.retain quick (Pair.choose one) i).offer.sample l = none
    rw [Native.retain]
    split
    next lt =>
      have member : quick[i] ∈ quick := List.getElem_mem lt
      have member := List.mem_append.mp member
      exact member.elim (fun h => freshAt _ _ _ h l) (fun h => freshAt _ _ _ h l)
    next => rfl
  intro c i _
  funext w l
  apply World.latestLane
  change ((fast.offer i).atChannel c).sample l = none
  rw [Choice.atChannel]
  split
  · exact raw i l
  · rfl

theorem nonempty : CompleteRun (DLayout.seed one) fastFits.fits fast :=
  specified _ _ rfl (Native.extendFair one quick)
    ((prefixes_iff (v := fast) rfl).mpr (fun n => Q1.Progress.Evening.provideCurrent rfl (current n)))

theorem positive (h : (Online.scan fast quick.length).2 = .accepted) :
    let n := (Online.scan fast quick.length).1
    First fast n ∧ Certified (DLayout.seed one) fastFits.fits fast n ∧
      CompleteRun (DLayout.seed one) fastFits.fits fast :=
  (sample.2.2 quick.length).success.mp h

#assert_proof_axioms fastFits
#assert_proof_axioms sample
#assert_proof_axioms current
#assert_proof_axioms nonempty
#assert_proof_axioms positive
#print axioms positive
end Q1.Progress.Output.Dispatch.Late.Probe
