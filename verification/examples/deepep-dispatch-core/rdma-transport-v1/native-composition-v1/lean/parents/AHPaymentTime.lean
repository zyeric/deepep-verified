import AHTime

/-! The named F2 issue and arrival occur inside the corresponding
native attempts. The amount alone is never used as an index. -/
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


variable {amount mark submit applyAt : Nat} {l m' j' : Fin (col s xs).length}
  {bill : Issue}

theorem issuedMono (good : ForwardCredit.Valid g) : Increasing g State.issued := by
  intro x y act path edge
  cases edge with
  | reader =>
    simp only [State.forward,State.issued]
    cases ForwardCredit.delta _ _ <;> exact Nat.le_refl _
  | coord scan =>
    exact (ForwardCredit.scan_update good scan (ForwardCredit.invariant good path).sound).2.1
  | _ => exact Nat.le_refl _

theorem appliedMono (g : Spec 8) : Increasing g State.applied := by
  intro x y act path edge
  cases edge with
  | applyCredit => exact Nat.le_add_right _ _
  | _ => exact Nat.le_refl _

theorem issuedHere {cf : List Frame} {l m j : Fin cf.length} {sample : ForwardCredit.Sample}
    (receipt : Origin g cf w sample bill l m j)
    (adv : bill.pre.head < bill.post.head) : Pass State.issued bill.post.head (cf.get l) := by
  rw [receipt.pre,receipt.post] at adv
  rw [receipt.post]
  exact ⟨adv,Nat.le_refl _⟩

theorem appliedHere {cf : List Frame} {l m j : Fin cf.length} {sample : ForwardCredit.Sample}
    (path : ForwardCredit.Run g x cf) (receipt : Origin g cf w sample bill l m j)
    (adv : bill.pre.head < bill.post.head) : Pass State.applied bill.post.head (cf.get m) := by
  have edge := path.edge_at m
  rw [receipt.applied] at edge
  unfold Pass
  generalize (cf.get m).before = v, (cf.get m).after = t at edge ⊢
  cases edge with
  | applyCredit _ fifo =>
    change v.applied < bill.post.head ∧ bill.post.head ≤ v.applied + (bill.post.head - bill.pre.head)
    omega

theorem paymentTime (before : Coupled u c d mark t fs)
    {extra : List Global} (path : Prefix (link a c d) (a.policy d) v (fs ++ extra))
    {l m j : Fin (col s (fs ++ extra)).length}
    (origin : Origin (spec a c d s) (col s (fs ++ extra)) w ((v.input s).cache w) bill l m j)
    (adv : bill.pre.head < bill.post.head)
    (lo : submit < mark) (hi : applyAt < mark)
    (commit : At (issued u d s) submit bill.post.head)
    (arrival : At (applied u d s) applyAt bill.post.head) :
    During u c d submit fs l.val ∧ During u c d applyAt fs m.val := by
  constructor
  · apply firstPass before lo s path (issuedMono (valid a c d s))
      (fun z => (z.scan d).issued s) (fun _ _ f => f.scanner.issued) _ _ (issuedHere origin adv)
    · exact Nat.lt_of_lt_of_eq commit.1 commit.2
    · exact Nat.le_of_eq commit.2.symm
  · apply firstPass before hi s path (appliedMono (spec a c d s))
      (fun z => (z.wire d s).applied) (fun _ _ f => f.applied) _ _
      (appliedHere (InFlight.Product.project path s).2 origin adv)
    · exact Nat.lt_of_lt_of_eq arrival.1 arrival.2
    · exact Nat.le_of_eq arrival.2.symm

#assert_proof_axioms paymentTime
end Q1.Progress.CreditBridge.Lift
