import LWSynthesis
import W2RiseLive

/-! Same control and prefix for the sparse graph and the graph
with added causal edges. Only the latter promises Flows. -/
namespace Q1.Progress.Output.Dispatch.Late.Client
open CommVerify.DeepEP.Normal Entrance PrefixData
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    {v : Pair.Trace B}

def Three (v : Pair.Trace B) (m : Nat) :=
  ∃ n, ∃ cut : Cut v n, ∃ h : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit h cut.done, ∃ c : ControlAt v m n,
      let y := W2.Full.fixedGraph u fit h cut.done
      let z := W2.Rise.model u fit h cut.done
      ModelAt u fit h cut.done a q ∧ Timeline c q ∧ Joined m q ∧
      q.Agree y ∧ q.Agree z ∧ y.Agree z ∧ Selected m y ∧ W2.Rise.Flows z ∧
      W2.Full.FirstAt c z ∧ W2.Full.prefixAt z = W2.Full.prefixAt y ∧ Joined m z ∧
      (∀ k, ∀ p : Provider v k, ∀ stop : v.Finished k,
        Preserved z p stop ∧ Joined m (W2.reindex z p stop)) ∧
      ∀ k, ∀ w : Pair.Trace B, ∀ start : w.state 0 = Pair.initial B,
        Viability.PairedSame w v k → Backs start k z

theorem atScan (cold : v.state 0 = Pair.initial B) (fuel m : Nat) :
    Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Three u fit v m := by
  rw [W2.Rise.firstAccepted u fit cold fuel m]
  constructor
  · rintro ⟨le,n,cut,h,a,q,c,model,track,eq,flows,window⟩
    let y := W2.Full.fixedGraph u fit h cut.done
    let z := W2.Rise.model u fit h cut.done
    obtain ⟨_,_,_,_,same,ag,_⟩ := W2.Rise.usable u fit h cut.done
    exact ⟨le,n,cut,h,a,q,c,model,track,joined q c.first,q.agree y,eq,ag,
      selected (h := h) (done := cut.done) c,flows,window,same,joined z c.first,
      fun _ p fin => joinedAtCuts u fit z c.first p fin,fun _ _ init pair => backs init pair z⟩
  rintro ⟨le,n,cut,h,a,q,c,model,track,_,_,ag,_,_,flows,window,_⟩
  exact ⟨le,n,cut,h,a,q,c,model,track,ag,flows,window⟩

theorem allThree (size : Within B) :
    (∃ m, Three u size.fits (Native.Joint.Execute.actual B) m) ∧
    ∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B,
      Report u size.fits w init ∧ (w.Fair ∧ ReadsLegal w ↔ ∃ m, Three u size.fits w m) := by
  obtain ⟨_,⟨m,one⟩,given,_⟩ := endToEnd u size
  constructor
  · obtain ⟨_,_,scan⟩ := given (Native.Joint.Execute.actual B) rfl
    exact ⟨m,((atScan u size.fits (v := Native.Joint.Execute.actual B) rfl m m).mp
      ((scan m m).mpr ⟨Nat.le_refl _,one⟩)).2⟩
  intro w init
  obtain ⟨answer,law,scan⟩ := given w init
  refine ⟨answer,law.trans ?_⟩
  constructor
  · rintro ⟨i,ok⟩
    exact ⟨i,((atScan u size.fits init i i).mp ((scan i i).mpr ⟨Nat.le_refl _,ok⟩)).2⟩
  rintro ⟨i,ok⟩
  exact ⟨i,((scan i i).mp ((atScan u size.fits init i i).mpr ⟨Nat.le_refl _,ok⟩)).2⟩

#assert_proof_axioms atScan
#assert_proof_axioms allThree
#print axioms allThree
end Q1.Progress.Output.Dispatch.Late.Client
