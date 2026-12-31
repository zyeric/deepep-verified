import EBPlan
import EBAnchor
import EBUse

/-! Same-trace entry points. A turn schedule is a sufficient provider.
The event-specific variant permits actual historical endpoints.
The public projections preserve the original grants, reports and clocks. -/
namespace Q1.Progress.Output.Evening
open CommVerify.DeepEP.Normal

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
  (cold : v.state 0 = Pair.initial B) (done : v.Finished n) (data : Payload B d)
  (small : Fits B d)

noncomputable def ofProvider (p : Provider v n d) : Projection v n d data where
  plan := Build.plan cold done data small p
  src := rfl
  lo := rfl
  experts := rfl
  pad := rfl
  aligned := Build.aligned cold done data small p
  packet := Build.packet cold done
  tape c s := Sender.tape (v.channel c) d s n
  accepted := Build.accepts cold done p
  clock c := Time.clock (v.channel c) d (Build.chan cold done c d)
  timed c := Time.timed (Time.anchored (Build.aligned cold done data small p)
    (Build.packet cold done) (fun _ _ => rfl) c)
  anchored := Time.anchored (Build.aligned cold done data small p)
    (Build.packet cold done) (fun _ _ => rfl)

noncomputable def project (reads : Reads v n d) : Projection v n d data :=
  ofProvider cold done data small reads.provider

noncomputable def projectFresh (now : Fresh v n) : Projection v n d data :=
  project cold done data small (fromFresh cold now d)

noncomputable def projectTurns (schedule : All.UsesTurns v) : Projection v n d data :=
  let z := projectFresh cold done data small (freshTurns schedule)
  { z with
    accepted := by
      intro c s
      exact (Sender.fromTurns v cold done schedule c d (Build.walk v n c d) s).2.2 (Build.matchRows v n c d s) }

/-- The causal rows are retained even when the same numeric tail or
cache is repeated. 'clock' belongs to the same input world and cut. -/
def Original {data : Payload B d} (z : Projection v n d data) :=
  ∀ c,
    (∀ s, z.tape c s = Sender.tape (v.channel c) d s n) ∧
    (∀ r, (z.plan.chan c).path r = Build.walk v n c d r) ∧
    z.clock c = Time.clock (v.channel c) d (z.plan.chan c) ∧
    (z.plan.chan c).capacity = 4 ∧ (z.plan.chan c).chunk = 2

theorem originalProvider (p : Provider v n d) :
    Original (ofProvider cold done data small p) := fun _ => ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩

theorem original (reads : Reads v n d) : Original (project cold done data small reads) :=
  originalProvider cold done data small reads.provider

theorem originalFresh (now : Fresh v n) : Original (projectFresh cold done data small now) :=
  original cold done data small (fromFresh cold now d)

theorem originalTurns (schedule : All.UsesTurns v) :
    Original (projectTurns cold done data small schedule) :=
  originalFresh cold done data small (freshTurns schedule)

#assert_proof_axioms ofProvider
#assert_proof_axioms project
#assert_proof_axioms projectFresh
#assert_proof_axioms projectTurns
#assert_proof_axioms original
#assert_proof_axioms originalFresh
#assert_proof_axioms originalTurns
#print axioms ofProvider
#print axioms project
#print axioms projectFresh
#print axioms projectTurns
#print axioms original
end Q1.Progress.Output.Evening
