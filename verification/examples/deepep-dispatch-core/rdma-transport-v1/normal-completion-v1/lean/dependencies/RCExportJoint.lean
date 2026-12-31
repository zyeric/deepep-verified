import CreditAgreement
import BZeroFrames
import RCJoint

/- Independent consumer of both frozen exports. All conclusions retain the
   caller's Pair.Trace and its original attempt clock. -/
namespace RCExportJoint
open Q1.Progress Q1.Progress.CreditBridge
open Q1.Progress.Native Q1.Progress.Native.Joint

theorem sameExecution {l : Launch} (v : Pair.Trace l)
    (cold : v.state 0 = Pair.initial l) (fair : v.Fair) :
    Mapping.Result v ∧
    (∀ c i, Lift.Certified l c (Lift.Tape (v.channel c) i) (v.state i c)) ∧
    ∃ n, CompleteHistory v n ∧ v.Finished n ∧
      ∀ c d s j, j < (l.slice c).total d s → 4 ≤ j →
        ∃ i h, Lift.NativeVote.CompleteReceipt (v.channel c) c d s n i j h ∧
          (∀ m, i < m → Lift.Stable l c d s (Lift.Tape (v.channel c) m) i j h) ∧
          (Lift.Reads (v.channel c) d n ↔ ∃ t f,
            Lift.Completed (v.channel c) c d n t f ∧
            Lift.NativeVote.Recognized (v.channel c) c d s i j h f) := by
  obtain ⟨cert,n,done,receipts⟩ := Lift.prefixAndFinish v cold fair
  refine ⟨Mapping.oneRun v cold,cert,n,completeHistory cold (atEnd cold done),done,?_⟩
  intro c d s j hi lo
  obtain ⟨i,h,_,paid,persistent,iffAt⟩ := receipts c d s j hi lo
  exact ⟨i,h,paid,persistent,iffAt⟩

abbrev actual := Execute.actual RCJoint.launch

theorem eightColumns : Mapping.Result actual ∧
    ∃ n, CompleteHistory actual n ∧
      ∀ c d s, ∃ i h,
        Lift.NativeVote.CompleteReceipt (actual.channel c) c d s n i 4 h ∧
        ∀ m, i < m →
          Lift.Stable RCJoint.launch c d s (Lift.Tape (actual.channel c) m) i 4 h := by
  obtain ⟨result,_,n,done,_,each⟩ := sameExecution actual rfl (Execute.fair RCJoint.launch)
  refine ⟨result,n,done,?_⟩
  intro c d s
  obtain ⟨i,h,paid,stable,_⟩ := each c d s 4
    (by rw [RCJoint.eightNonempty]; decide) (by decide)
  exact ⟨i,h,paid,stable⟩

theorem immutableAcrossPrefixes {l : Launch} {c d s : D}
    {p q : List Attempt} {i k j : Nat} {h g : Lift.NativeVote.Index}
    (retained : p <+: q) (old : Lift.Stable l c d s p i j h)
    (later : Lift.Stable l c d s q k j g) : i = k ∧ h = g :=
  (old.weaken retained).only later

theorem actualTick {l : Launch} {c d : D} {s : S} {j : Nat}
    {p : List Attempt} {x y : World} {o : Attempt}
    (before : Lift.Certified l c p x)
    (tick : World.tick (l.slice c) o x = some y) (wrap : 4 ≤ j)
    (change : column (l.slice c) x c d s ≠ column (l.slice c) y c d s) :
    Lift.Certified l c (p ++ [o]) y ∧
    ((¬covered x d s j ∧ covered y d s j) ↔
      ∃ h, Lift.Stable l c d s (p ++ [o]) p.length j h) ∧
    ∀ u, Lift.Continues u (p ++ [o]) →
      Lift.Motion (a := l.slice c) u c d s p.length :=
  ⟨before.step tick,(before.edge tick d s j wrap).2,(before.change tick change).2⟩

#assert_proof_axioms sameExecution
#assert_proof_axioms eightColumns
#assert_proof_axioms immutableAcrossPrefixes
#assert_proof_axioms actualTick
#print axioms sameExecution
#print axioms eightColumns
#print axioms actualTick
end RCExportJoint
