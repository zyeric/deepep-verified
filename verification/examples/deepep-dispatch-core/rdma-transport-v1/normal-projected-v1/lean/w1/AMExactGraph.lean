import AMSpectrum
import AMSevenIncomparable
import AMAcrossAll
import AMFinalClient

/-! One graph for every posting, admissible target and clock family.
The entire successful graph, the projection of old prefixes, and
the newly constructed execution remain distinct objects. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 33000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}

structure ExactGraph (z : Supplied u fit h done) : Prop extends Mapped z where
  anyRelation : ∀ p C M,
    (∃ X, Channel.Joint z p C X ∧ Channel.Realizes z p M X) ↔ Channel.Admissible z p C M
  greatest : ∀ p C, (∀ t, C t → ByRead p t) →
    let X := Channel.greatest z p C
    Channel.Joint z p C X ∧
    ∀ i j e f, Channel.Image p z.source i e → Channel.Image p z.source j f →
      (X.cause i j ↔ z.source.g.x.cause e f ∧ RobustFor u h.cold p C i j) ∧
      ∀ Y, Channel.Joint z p C Y → Y.cause i j → X.cause i j
  unrestricted : ∀ p : Posting v,
    let C := fun _ : Issue v → Nat => False
    let X := Channel.greatest z p C
    Channel.Joint z p C X ∧ Channel.Realizes z p z.source.g.x.cause X
  universal : ∀ p C R, Delivers z p C R →
    (Channel.AllDevice z p R ↔ ¬ Nonempty (Issue v)) ∧
    ∀ d, ∀ a : Channel.Visit v d n, ∀ f g : F, f ≠ g → Channel.PullFailure z p a f g C R

theorem exactGraph (main : Endpoint (W2.Rise.model u fit h done)) :
    ExactGraph (W2.Rise.model u fit h done) := by
  have fixed0 := onGraph main
  refine ⟨mapped fixed0,fun _ _ _ => Channel.spectrum_iff fixed0,?_,
    Channel.unrestricted fixed0,?_⟩
  · intro p C bound X
    refine ⟨Channel.greatestJoint fixed0 bound,?_⟩
    intro i j e f a b
    exact ⟨Channel.greatest_iff fixed0 bound a b,fun _ => Channel.largest fixed0 bound a b⟩
  intro p C R sent
  exact ⟨Channel.canonicalAll_iff u fit h done main ((delivers_iff p C fixed0).mp sent).1
      ((exactOrder p C fixed0).mp sent).1,
    fun _ a f g ne => Channel.incomparableTrial fixed0 a f g
      (Channel.canonicalPulls u fit h done a f g ne) sent⟩

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (fit : ∀ d, Output.Evening.Fits B d)

def Receipt (v : Pair.Trace B) (m : Nat) :=
  ∃ h : Provider v m, ∃ first : First v m,
    let z := W2.Rise.model u fit h first.1
    let a := W2.Full.Canon.cells u h.cold m
    let x := Retag.layered fit h first.1 a
    ExactGraph z ∧ ModelAt u fit h first.1 a x ∧
      Retag.Relates fit h first.1 z x ∧ Retag.Transport z x

theorem receipt_iff (m : Nat) : Receipt u fit v m ↔ Delivered u fit v m := by
  constructor
  · rintro ⟨h,first,all,rest⟩
    exact ⟨h,first,all.toMapped,rest⟩
  rintro ⟨h,first,all,rest⟩
  exact ⟨h,first,exactGraph all.fixed.base.endpoint,rest⟩

def Continuation (k : Nat) :=
  ∃ w m, ∃ same : Viability.PairedSame v w k, ∃ ok : Provider w m, ∃ first : First w m,
    let z := W2.Rise.model u fit ok first.1
    let a := W2.Full.Canon.cells u ok.cold m
    let x := Retag.layered fit ok first.1 a
    ExactGraph z ∧ Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧
      Retag.Relates fit ok first.1 z x ∧ Retag.Transport z x ∧
      ∀ p : Posting v, Cross.Due p k ↔ ∃ q : Posting w,
        Cross.Transfers z same cold p q ∧ Crossing.GraphTransfers z k cold p q

theorem continuation_iff (k : Nat) : Checked v k ↔ Continuation u cold fit k := by
  rw [Crossing.checkedGraphLift_iff u fit cold k]
  constructor
  · rintro ⟨w,m,same,ok,first,mapped0,rest⟩
    exact ⟨w,m,same,ok,first,exactGraph mapped0.fixed.base.endpoint,rest⟩
  rintro ⟨w,m,same,ok,first,all,rest⟩
  exact ⟨w,m,same,ok,first,all.toMapped,rest⟩

structure Projected (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  fields : Final u fit v cold
  finite : ∀ k, Checked v k ↔ Continuation u cold fit k
  same : ∀ k, Receipt u fit v k ↔ Success u fit v k
  scanning : ∀ fuel m, Online.packed v fuel = (m,.accepted) ↔ m ≤ fuel ∧ Receipt u fit v m
  progress : OneReady v ∧ (∀ i, Guard v i) ↔ ∃ m, Receipt u fit v m
  scheduler : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Receipt u fit v m

theorem projectedRun : Projected u fit v cold := by
  have cert := finalRun u cold fit
  have eq (m) := receipt_iff (v := v) u fit m
  refine ⟨cert,continuation_iff u cold fit,fun k => (eq k).trans (cert.original k),?_,
    cert.progress.trans (exists_congr eq).symm, cert.scheduler.trans (exists_congr eq).symm⟩
  intro fuel m
  rw [cert.accepted,eq]

theorem endToEndProjected (size : Within B) :
    (∃ m, Receipt u size.fits (Native.Joint.Execute.actual B) m) ∧
    (∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B, Projected u size.fits w init) ∧
    ∀ f : Nat → Choice, Projected u size.fits (play B f) rfl ∧
      (OneReady (play B f) ∧ Accepted B f ↔ ∃ m, Receipt u size.fits (play B f) m) := by
  obtain ⟨⟨m,win⟩,_,all⟩ := (endToEndFields u).2.2 size
  refine ⟨⟨m,(receipt_iff u size.fits m).mpr win⟩,fun _ init => projectedRun u init size.fits,?_⟩
  intro f
  exact ⟨projectedRun u rfl size.fits,(all f).2.trans
    (exists_congr fun k => (receipt_iff u size.fits k).symm)⟩

#assert_proof_axioms exactGraph
#assert_proof_axioms receipt_iff
#assert_proof_axioms continuation_iff
#assert_proof_axioms projectedRun
#assert_proof_axioms endToEndProjected
#print axioms endToEndProjected
end Q1.Progress.Output.Dispatch.Late.Night.AM
