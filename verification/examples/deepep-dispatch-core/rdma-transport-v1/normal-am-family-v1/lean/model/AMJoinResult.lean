import AMJoinStrength

/-! One fixed least augmented execution per terminal trace or
per chosen continuation. The existence proof precedes every request
for a posting or a synchronized comparison. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

variable {B : Launch} (u : DLayout.SharedInput B) {v : Pair.Trace B}
    (cold : v.state 0 = Pair.initial B) (fit : ∀ d, Output.Evening.Fits B d)

def Minimal (v : Pair.Trace B) (n : Nat) :=
  ∃ h : Provider v n, ∃ first : First v n,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold n
    let x := Retag.layered fit h first.1 a
    Strength z ∧ (∃ H Y, BasisGraph z (Posting.now v) H Y) ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem minimal_iff (n : Nat) : Minimal u fit v n ↔ Joined u fit v n := by
  constructor
  · rintro ⟨h,first,main,_,rest⟩
    exact ⟨h,first,main.toJoinedGraph,rest⟩
  rintro ⟨h,first,main,rest⟩
  have strong := strengthen main.fixed.base.endpoint
  exact ⟨h,first,strong,fixedFirst strong,rest⟩

def MinimalSuffix (k : Nat) :=
  ∃ w m, ∃ same : Viability.PairedSame v w k, ∃ ok : Provider w m, ∃ first : First w m,
    let z := W2.Rise.model u fit ok first.1
    let a := W2.Full.Canon.cells u ok.cold m
    let x := Retag.layered fit ok first.1 a
    Strength z ∧ (∃ H Y, BasisGraph z (Posting.now w) H Y) ∧ Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧
      Retag.Relates fit ok first.1 z x ∧ Retag.Transport z x ∧
      ∀ p : Posting v, Cross.Due p k ↔ ∃ q : Posting w,
        Cross.Transfers z same cold p q ∧ Handoff z k cold p q

theorem minimalSuffix_iff (k : Nat) : Checked v k ↔ MinimalSuffix u cold fit k := by
  rw [joinedSuffix_iff u cold fit k]
  constructor
  · rintro ⟨w,m,same,ok,first,main,rest⟩
    have strong := strengthen main.fixed.base.endpoint
    exact ⟨w,m,same,ok,first,strong,fixedFirst strong,rest⟩
  rintro ⟨w,m,same,ok,first,main,_,rest⟩
  exact ⟨w,m,same,ok,first,main.toJoinedGraph,rest⟩

structure MinimalRun (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  joined : JoinedRun u fit v cold
  extend : ∀ k, Checked v k ↔ MinimalSuffix u cold fit k
  same : ∀ m, Minimal u fit v m ↔ Success u fit v m
  scanning : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Minimal u fit v m
  finished : ∀ n, Checked v n ∧ v.Finished n ↔ ∃ m, m ≤ n ∧ Minimal u fit v m
  unique : ∀ m n, Minimal u fit v m → Minimal u fit v n → m = n
  progress : OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Minimal u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Minimal u fit v m

theorem minimalRun : MinimalRun u fit v cold := by
  have old := joinedRun u cold fit
  have eq (m) := minimal_iff (v := v) u fit m
  refine ⟨old,minimalSuffix_iff u cold fit,fun m => (eq m).trans (old.same m),?_,?_,
    fun m n a b => old.unique m n ((eq m).mp a) ((eq n).mp b),
    old.progress.trans (exists_congr eq).symm,old.scheduler.trans (exists_congr eq).symm⟩
  · intro fuel m
    rw [old.scanning,eq]
  intro n
  rw [old.finished]
  exact exists_congr fun m => and_congr_right fun _ => (eq m).symm

theorem endToEndMinimal :
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Safety u w init) ∧
    (Within B ↔ HasPlans u) ∧
    ∀ size : Within B,
      (∃ m, Minimal u size.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, MinimalRun u size.fits w init) ∧
      ∀ f : Nat → Choice, MinimalRun u size.fits (play B f) rfl ∧
        (OneReady (play B f) ∧ Accepted B f ↔ ∃ m, Minimal u size.fits (play B f) m) := by
  refine ⟨fun _ init => safety u init,plans_iff u,?_⟩
  intro size
  obtain ⟨⟨m,win⟩,_,all⟩ := (endToEndJoined u).2.2 size
  refine ⟨⟨m,(minimal_iff u size.fits m).mpr win⟩,fun _ init => minimalRun u init size.fits,?_⟩
  intro f
  exact ⟨minimalRun u rfl size.fits,(all f).2.trans
    (exists_congr fun k => (minimal_iff u size.fits k).symm)⟩

#assert_proof_axioms minimal_iff
#assert_proof_axioms minimalSuffix_iff
#assert_proof_axioms minimalRun
#assert_proof_axioms endToEndMinimal
#print axioms endToEndMinimal
end Q1.Progress.Output.Dispatch.Late.Night.AM
