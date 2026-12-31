import AMGateHandoff

/-! Global contract for M. Before asking for any posting, execution,
cut, retiming, projection or field, choose one completion and one
supplied graph. The original trace's open safety needs no fit bound.
No accepting trace is inferred from the field table alone. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

variable {B : Launch} (u : DLayout.SharedInput B) {v : Pair.Trace B}
    (cold : v.state 0 = Pair.initial B) (fit : ∀ d, Output.Evening.Fits B d)

def Timed (v : Pair.Trace B) (n : Nat) :=
  ∃ h : Provider v n, ∃ first : First v n,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold n
    let x := Retag.layered fit h first.1 a
    TimedGraph z ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem timed_iff (n : Nat) : Timed u fit v n ↔ Receipt u fit v n := by
  constructor
  · rintro ⟨h,first,main,rest⟩
    exact ⟨h,first,main.toExactGraph,rest⟩
  rintro ⟨h,first,main,rest⟩
  exact ⟨h,first,timedGraph main.fixed.base.endpoint,rest⟩

def TimedSuffix (k : Nat) :=
  ∃ w m, ∃ same : Viability.PairedSame v w k, ∃ ok : Provider w m, ∃ first : First w m,
    let z := W2.Rise.model u fit ok first.1
    let a := W2.Full.Canon.cells u ok.cold m
    let x := Retag.layered fit ok first.1 a
    TimedGraph z ∧ Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧
      Retag.Relates fit ok first.1 z x ∧ Retag.Transport z x ∧
      ∀ p : Posting v, Cross.Due p k ↔ ∃ q : Posting w,
        Cross.Transfers z same cold p q ∧ Handoff z k cold p q

theorem timedSuffix_iff (k : Nat) : Checked v k ↔ TimedSuffix u cold fit k := by
  rw [continuation_iff u cold fit k]
  constructor
  · rintro ⟨w,m,same,ok,first,main,along,model,rel,transport,all⟩
    refine ⟨w,m,same,ok,first,timedGraph main.fixed.base.endpoint,along,model,rel,transport,?_⟩
    intro p
    rw [all]
    exact exists_congr fun q => and_congr_right fun _ =>
      ⟨handoff,fun strong => strong.toGraphTransfers⟩
  rintro ⟨w,m,same,ok,first,main,along,model,rel,transport,all⟩
  refine ⟨w,m,same,ok,first,main.toExactGraph,along,model,rel,transport,?_⟩
  intro p
  rw [all]
  exact exists_congr fun q => and_congr_right fun _ =>
    ⟨fun strong => strong.toGraphTransfers,handoff⟩

structure TimedRun (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  projected : Projected u fit v cold
  extend : ∀ k, Checked v k ↔ TimedSuffix u cold fit k
  same : ∀ m, Timed u fit v m ↔ Success u fit v m
  scanning : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Timed u fit v m
  finished : ∀ n, Checked v n ∧ v.Finished n ↔ ∃ m, m ≤ n ∧ Timed u fit v m
  unique : ∀ m n, Timed u fit v m → Timed u fit v n → m = n
  progress : OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Timed u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Timed u fit v m

theorem timedRun : TimedRun u fit v cold := by
  have old := projectedRun u cold fit
  have eq (m) := timed_iff (v := v) u fit m
  have same (m) := (eq m).trans (receipt_iff u fit m)
  refine ⟨old,timedSuffix_iff u cold fit,fun m => (eq m).trans (old.same m),?_,?_,
    fun m n a b => old.fields.unique m n ((same m).mp a) ((same n).mp b),
    old.progress.trans (exists_congr eq).symm,old.scheduler.trans (exists_congr eq).symm⟩
  · intro fuel m
    rw [old.scanning,eq]
  intro n
  rw [old.fields.terminal]
  exact exists_congr fun m => and_congr_right fun _ => (same m).symm

theorem endToEndGates :
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Safety u w init) ∧
    (Within B ↔ HasPlans u) ∧
    ∀ size : Within B,
      (∃ m, Timed u size.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, TimedRun u size.fits w init) ∧
      ∀ f : Nat → Choice, TimedRun u size.fits (play B f) rfl ∧
        (OneReady (play B f) ∧ Accepted B f ↔ ∃ m, Timed u size.fits (play B f) m) := by
  refine ⟨fun _ init => safety u init,plans_iff u,?_⟩
  intro size
  obtain ⟨⟨m,win⟩,_,all⟩ := endToEndProjected u size
  refine ⟨⟨m,(timed_iff u size.fits m).mpr win⟩,fun _ init => timedRun u init size.fits,?_⟩
  intro f
  exact ⟨timedRun u rfl size.fits,(all f).2.trans
    (exists_congr fun k => (timed_iff u size.fits k).symm)⟩

#assert_proof_axioms timed_iff
#assert_proof_axioms timedSuffix_iff
#assert_proof_axioms timedRun
#assert_proof_axioms endToEndGates
#print axioms endToEndGates
end Q1.Progress.Output.Dispatch.Late.Night.AM
