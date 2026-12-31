import W2Local

namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open EveningC.Reuse.Projection (Op)
open W2.Open.Landing
open scoped Classical
variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {d : D}
set_option maxHeartbeats 1500000

theorem sameLanding (same : Viability.PairedSame v w n) (a : Direct.Bytes B d)
    (z : Op) (live : access v d z ≠ .other) (seen : (mark v d z).1 < n) :
    access v d z = access w d z ∧ word v a z = word w a z ∧ mark v d z = mark w d z := by
  cases z with
  | port => exact (live rfl).elim
  | put c s q f =>
    have found : Ever v d c s q := by
      apply Classical.byContradiction
      intro missing
      exact live (by rw [access,ite_eq_right missing])
    obtain ⟨m,t,k,x⟩ := found
    rw [marked x] at seen
    have y := copyReservation same (show EveningC.Reuse.Reserved v d n c s q t k
      from ⟨seen,x.pack,x.member,x.ticket⟩)
    have l : Ever v d c s q := ⟨m,t,k,x⟩
    have r : Ever w d c s q := ⟨n,t,k,y⟩
    exact ⟨by simp only [access,ite_eq_left l,ite_eq_left r],
      (payload a x f).trans (payload a y f).symm,(marked x f).trans (marked y f).symm⟩
  | get c s r q op i f =>
    have hit : EveningC.Reuse.Access (v.channel c) d s r q op i ∧ EveningC.Reuse.ReadsWord op f := by
      apply Classical.byContradiction
      intro missing
      exact live (by rw [access,ite_eq_right missing])
    have also := And.intro (copyAccess same hit.1 seen) hit.2
    exact ⟨by simp only [access,ite_eq_left hit,ite_eq_left also],rfl,rfl⟩

#assert_proof_axioms sameLanding
end W2.Stream
