import AMCollect
import AMFieldTransfers
import AMUnified
import AMMandatory

/-! One first completion and one graph, before all postings,
executions, cuts and field observations. For a finite checked prefix,
choose the completion before looking at any posting or execution.
The open part is independent of Fits. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent)
open Entrance FieldOrder
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open EveningC.SerialCut (program)
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

variable {B : Launch} (u : DLayout.SharedInput B) {v : Pair.Trace B}
    (cold : v.state 0 = Pair.initial B) (fit : ∀ d, Output.Evening.Fits B d)

structure Safety (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  base : Open u v cold
  field : ∀ p : Posting v, ∀ R,
    let P := ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R
    ((∃ X, Consistent P X) ∧ ∀ Y, Consistent P Y → Faithful u cold p R Y) ↔
      Acyclic R ∧ ∀ i j, servedSteps u cold p i j → Chain R i j

theorem safety : Safety u v cold :=
  ⟨openAll u cold,fun p _ => openExact u cold p⟩

def Delivered (v : Pair.Trace B) (m : Nat) :=
  ∃ h : Provider v m, ∃ first : First v m,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold m
    let x := Retag.layered fit h first.1 a
    Mapped z ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem delivered_iff (m : Nat) : Delivered u fit v m ↔ Built u fit v m := by
  constructor
  · rintro ⟨h,first,main,rest⟩
    exact ⟨h,first,main.fixed.base,rest⟩
  rintro ⟨h,first,main,rest⟩
  exact ⟨h,first,canonicalMapped main.endpoint,rest⟩

def Extend (n : Nat) :=
  ∃ w m, ∃ same : Viability.PairedSame v w n, ∃ ok : Provider w m, ∃ first : First w m,
    let z := W2.Rise.model u fit ok first.1
    let a := W2.Full.Canon.cells u ok.cold m
    let x := Retag.layered fit ok first.1 a
    Mapped z ∧ Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧
      Retag.Relates fit ok first.1 z x ∧ Retag.Transport z x ∧
      ∀ p : Posting v, Cross.Due p n ↔ ∃ q : Posting w,
        Cross.Transfers z same cold p q ∧ Crossing.Transfers z n cold p q

theorem extend_iff (n : Nat) : Checked v n ↔ Extend u cold fit n := by
  rw [Crossing.checkedLift_iff u fit cold n]
  constructor
  · rintro ⟨w,m,same,h,first,base,rest⟩
    exact ⟨w,m,same,h,first,canonicalMapped base.target.endpoint,base,rest⟩
  rintro ⟨w,m,same,h,first,_,rest⟩
  exact ⟨w,m,same,h,first,rest⟩

structure Final (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  base : Total u fit v cold
  openRun : Safety u v cold
  lift : ∀ n, Checked v n ↔ Extend u cold fit n
  accepted : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Delivered u fit v m
  original : ∀ m, Delivered u fit v m ↔ Success u fit v m
  atFirst : ∀ m, Delivered u fit v m ↔ First v m ∧ Checked v m
  progress : OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Delivered u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Delivered u fit v m
  terminal : ∀ n, Checked v n ∧ v.Finished n ↔ ∃ m, m ≤ n ∧ Delivered u fit v m
  unique : ∀ m n, Delivered u fit v m → Delivered u fit v n → m = n

theorem finalRun : Final u fit v cold := by
  have old := total u cold fit
  have eq (m) := delivered_iff (v := v) u fit m
  refine ⟨old,safety u cold,extend_iff u cold fit,?_,fun m => (eq m).trans (old.original m),
    fun m => (eq m).trans (old.atFirst m),old.progress.trans (exists_congr eq).symm,
    old.scheduler.trans (exists_congr eq).symm,?_,fun m n x y =>
      old.unique m n ((eq m).mp x) ((eq n).mp y)⟩
  · intro fuel m
    rw [old.accepted,eq]
  intro n
  rw [old.terminal]
  exact exists_congr fun m => and_congr_right fun _ => (eq m).symm

theorem endToEndFields :
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Safety u w init) ∧
    (Within B ↔ HasPlans u) ∧
    ∀ size : Within B,
      (∃ m, Delivered u size.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Final u size.fits w init) ∧
      ∀ f : Nat → Choice, Final u size.fits (play B f) rfl ∧
        (OneReady (play B f) ∧ Accepted B f ↔
          ∃ m, Delivered u size.fits (play B f) m) := by
  refine ⟨fun _ init => safety u init,plans_iff u,?_⟩
  intro size
  obtain ⟨⟨m,main⟩,_,all⟩ := endToEnd u size
  refine ⟨⟨m,(delivered_iff u size.fits m).mpr main⟩,fun _ init => finalRun u init size.fits,?_⟩
  intro f
  exact ⟨finalRun u rfl size.fits,(all f).2.trans
    (exists_congr fun k => (delivered_iff u size.fits k).symm)⟩

#assert_proof_axioms safety
#assert_proof_axioms delivered_iff
#assert_proof_axioms extend_iff
#assert_proof_axioms finalRun
#assert_proof_axioms endToEndFields
#print axioms endToEndFields
end Q1.Progress.Output.Dispatch.Late.Night.AM
