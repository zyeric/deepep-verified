import AHMinIssue

/-! The phantom head is consequential. Every installation of ticket
four on a continuation retaining this ballot must use that particular
grant of three. If the suffix polls current words, the admission and
the applied endpoint even agree exactly. The decisive report does not. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Three
open Trial (five input)
open NativeVote (Receipt CompleteReceipt Row)
variable {baseRun v' : Run input} {origin poll charge : Nat}
variable {h : NativeVote.Index}

theorem amountBound (x : Receipt baseRun 0 0 i 4 h) : h.amount ≤ 4 := by
  obtain ⟨one,two,three,four,five⟩ := x.order
  have limit : h.amount ≤ (baseRun.state (h.issue+1)).ready 0 0 := by
    have p := (baseRun.sound (h.issue+1)).project
    have l := p.links 0 0
    have bound : issued baseRun 0 0 (h.issue+1) ≤ (baseRun.state (h.issue+1)).ready 0 0 :=
      Nat.le_trans (p.issued 0 0 0) (Nat.le_trans (p.inspected 0 0 0)
        (Nat.le_trans l.visible l.submitted))
    exact Nat.le_trans (Nat.le_of_eq x.issue.2.symm) bound
  exact Nat.le_of_not_gt fun lt =>
    x.install.fresh.1 (coveredMono baseRun 0 0 (i := h.issue+1) (by omega)
      (.inl (Nat.lt_of_lt_of_le lt limit)))

theorem PassAt.decisive (x : PassAt baseRun n) (claim : Receipt baseRun 0 0 i 4 h) :
    h.issue = n+16 ∧ h.amount = 3 := by
  have hi := amountBound claim
  have threshold := claim.threshold
  have post := x.rise.2
  have old : issued baseRun 0 0 (n+16) = 0 := x.next.2.2.1
  have real := claim.issue.2
  have le (j k : Nat) (h : j ≤ k) : issued baseRun 0 0 j ≤ issued baseRun 0 0 k :=
    ((baseRun.grows h).link 0 0).issued
  rcases Nat.lt_trichotomy h.issue (n+16) with before|atNow|after
  · have early := le (h.issue+1) _ before; omega
  · rw [atNow] at real; exact ⟨atNow,real.symm.trans post⟩
  have prior : 3 ≤ issued baseRun 0 0 h.issue := Nat.le_trans (Nat.le_of_eq post.symm) (le _ _ after)
  omega

structure Miss (u : Run input) (c : D) (n m i : Nat) (h : NativeVote.Index) : Prop where
  completion : CompleteReceipt u c 0 0 m i 4 h
  bill : h.issue = n+16 ∧ h.amount = 3
  real : At (issued u 0 0) (n+16) 3
  cache : h.sample = h.amount
  ballot : Row u 0 0 7 h.issue h.amount (n+15) 28 4
  effective : NativeVote.value u 0 0 7 (n+15) = 3
  missing : ∀ k, report u 0 0 7 k ≠ 3
  gap : Breaks u 0 (n+15)
  first : ∀ j, Exact u c 0 j ↔ j ≤ n+15
  fixed : Stable Trial.five 0 0 0 (Tape u (i+1)) i 4 h

theorem PassAt.reused (x : PassAt baseRun n)
    (now : FreshAfter baseRun (n+17)) {m : Nat} (endAt : Complete input (baseRun.cut m)) :
    ∃ i h, Miss baseRun 0 n m i h := by
  obtain ⟨i,h,full⟩ := NativeVote.finish x.init endAt
    (by rw [Trial.geometry.1]; decide : 4 < input.total 0 0) (by decide) 0
  have claim := full.paid
  obtain ⟨atNow,amt⟩ := x.decisive claim
  obtain ⟨e₁,e₂,_,_,_⟩ := claim.order
  have same : h.sample = h.amount := by
    have seen := claim.sampled.2.2.1
    rw [now _ (by omega)] at seen
    exact (claim.covers.exact.mpr ⟨h.read,Nat.le_refl _,seen⟩).symm
  have len : (Tape baseRun (i+1)).length = i+1 := by simp [Tape]
  refine ⟨i,h,full,⟨atNow,amt⟩,x.rise,same,?_,?_,x.absent,x.broken,x.broken.sharp 0,
    stable ⟨x.init,by rw [len]⟩ (by rw [len]; omega) claim⟩
  · rw [atNow,amt]; exact x.voter
  rw [NativeVote.value,ite_eq_right (by rw [x.asked]; simp)]
  exact x.effective

theorem exampleOnAny :
    ∃ n, PassAt (driven n) n ∧
      ∀ v : Run input, Same (driven n) v (n+17) →
      FreshAfter v (n+17) → ∀ m, Complete input (v.cut m) → ∃ i h, Miss v 0 n m i h := by
  obtain ⟨n,pass⟩ := feasible
  exact ⟨n,pass,fun _ same now _ done => (pass.transfer same).reused now done⟩

#assert_proof_axioms amountBound
#assert_proof_axioms PassAt.decisive
#assert_proof_axioms PassAt.reused
#assert_proof_axioms exampleOnAny
#print axioms exampleOnAny
end Three
end Q1.Progress.CreditBridge.Lift
