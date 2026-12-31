import AMJoinRecorded

/-! Consume the same graph and the same terminal or continuation
witness. Attach all wrapped payments without assuming progress,
time bounds or a reduced set of logical readers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

variable {B : Launch} (u : DLayout.SharedInput B) {v : Pair.Trace B}
    (cold : v.state 0 = Pair.initial B) (fit : ∀ d, Output.Evening.Fits B d)

def Financed (v : Pair.Trace B) (n : Nat) :=
  ∃ h : Provider v n, ∃ first : First v n,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold n
    let x := Retag.layered fit h first.1 a
    Strength z ∧ (∃ H Y, Recorded z (Posting.now v) H Y) ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem financed_iff (n : Nat) : Financed u fit v n ↔ Minimal u fit v n := by
  constructor
  · rintro ⟨h,first,main,⟨H,Y,g⟩,rest⟩
    exact ⟨h,first,main,⟨H,Y,g.toBasisGraph⟩,rest⟩
  rintro ⟨h,first,main,⟨H,Y,g⟩,rest⟩
  exact ⟨h,first,main,⟨H,Y,Join.recorded main.fixed g⟩,rest⟩

def FinancedSuffix (k : Nat) :=
  ∃ w m, ∃ same : Viability.PairedSame v w k, ∃ ok : Provider w m, ∃ first : First w m,
    let z := W2.Rise.model u fit ok first.1
    let a := W2.Full.Canon.cells u ok.cold m
    let x := Retag.layered fit ok first.1 a
    Strength z ∧ (∃ H Y, Recorded z (Posting.now w) H Y) ∧ Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧
      Retag.Relates fit ok first.1 z x ∧ Retag.Transport z x ∧
      ∀ p : Posting v, Cross.Due p k ↔ ∃ q : Posting w,
        Cross.Transfers z same cold p q ∧ Handoff z k cold p q

theorem financedSuffix_iff (k : Nat) : Checked v k ↔ FinancedSuffix u cold fit k := by
  rw [minimalSuffix_iff u cold fit k]
  constructor
  · rintro ⟨w,m,same,ok,first,main,⟨H,Y,g⟩,rest⟩
    exact ⟨w,m,same,ok,first,main,⟨H,Y,Join.recorded main.fixed g⟩,rest⟩
  rintro ⟨w,m,same,ok,first,main,⟨H,Y,g⟩,rest⟩
  exact ⟨w,m,same,ok,first,main,⟨H,Y,g.toBasisGraph⟩,rest⟩

structure FinancedRun (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  minimal : MinimalRun u fit v cold
  extend : ∀ k, Checked v k ↔ FinancedSuffix u cold fit k
  same : ∀ m, Financed u fit v m ↔ Success u fit v m
  scanning : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Financed u fit v m
  finished : ∀ n, Checked v n ∧ v.Finished n ↔ ∃ m, m ≤ n ∧ Financed u fit v m
  unique : ∀ m n, Financed u fit v m → Financed u fit v n → m = n
  progress : OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Financed u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Financed u fit v m

theorem financedRun : FinancedRun u fit v cold := by
  have old := minimalRun u cold fit
  have eq (m) := financed_iff (v := v) u fit m
  refine ⟨old,financedSuffix_iff u cold fit,fun m => (eq m).trans (old.same m),?_,?_,
    fun m n a b => old.unique m n ((eq m).mp a) ((eq n).mp b),
    old.progress.trans (exists_congr eq).symm,old.scheduler.trans (exists_congr eq).symm⟩
  · intro fuel m
    rw [old.scanning,eq]
  intro n
  rw [old.finished]
  exact exists_congr fun m => and_congr_right fun _ => (eq m).symm

theorem endToEndFinanced :
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Safety u w init) ∧
    (Within B ↔ HasPlans u) ∧
    ∀ size : Within B,
      (∃ m, Financed u size.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, FinancedRun u size.fits w init) ∧
      ∀ f : Nat → Choice, FinancedRun u size.fits (play B f) rfl ∧
        (OneReady (play B f) ∧ Accepted B f ↔ ∃ m, Financed u size.fits (play B f) m) := by
  refine ⟨fun _ init => safety u init,plans_iff u,?_⟩
  intro size
  obtain ⟨⟨m,win⟩,_,all⟩ := (endToEndMinimal u).2.2 size
  refine ⟨⟨m,(financed_iff u size.fits m).mpr win⟩,fun _ init => financedRun u init size.fits,?_⟩
  intro f
  exact ⟨financedRun u rfl size.fits,(all f).2.trans
    (exists_congr fun k => (financed_iff u size.fits k).symm)⟩

#assert_proof_axioms financed_iff
#assert_proof_axioms financedSuffix_iff
#assert_proof_axioms financedRun
#assert_proof_axioms endToEndFinanced
#print axioms endToEndFinanced
end Q1.Progress.Output.Dispatch.Late.Night.AM
