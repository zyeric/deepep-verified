import SamePrefix
import AHNecessary

/-! The projected boundary is prospective and includes in-flight
payments. The actual B warp still cannot reserve against a grant
which has not been applied. -/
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

open InFlight.Product (May Quick)
open Extra.Fifo (At Cross find)

theorem noLand (ok : (u.state i).Sound a)
    (blocked : applied u d s i + 4 ≤ j) : ¬ covered (u.state i) d s j := by
  intro covered
  obtain ⟨t,mem,packed,rfl⟩ := ((ok.tx s).lane d).marked j covered
  exact Nat.not_lt_of_ge blocked (((ok.tx s).admitted _ packed).2.2 d mem)

theorem noPack {token : Nat} (hit : token ∈ a.tokens d s)
    (blocked : applied u d s i + 4 ≤ a.ticket d s token) : ((u.state i).tx s).packed token = false := by
  exact Bool.eq_false_iff.mpr fun yes =>
    (Nat.not_lt_of_ge blocked) ((((u.sound i).tx s).admitted _ yes).2.2 d hit)

theorem denied (cut : Coupled u c d i t fs) (limit : j < a.total d s)
    (blocked : issued u d s i + 4 ≤ j) (w : W) :
    (¬May (link a c d) (a.policy d) t s w j) ∧
    (¬Quick (link a c d) (a.policy d) t s w j) := by
  have appliedBound : applied u d s i ≤ issued u d s i := ((u.sound i).wire d s).grants.bound
  have absent := noLand (u := u) (d := d) (s := s) (j := j) (u.sound i) (by omega)
  obtain ⟨iff',quick⟩ := boundary cut.snapshot cut.path limit absent w
  have reject := fun ok => Nat.not_lt_of_ge blocked (iff'.mp ok)
  exact ⟨reject,fun yes => reject (quick.mpr yes)⟩

theorem available (cut : Coupled u c d i t fs) (limit : j < a.total d s)
    (unpaid : applied u d s i + 4 ≤ j) (promised : j < issued u d s i + 4) (w : W) :
    May (link a c d) (a.policy d) t s w j ∧ Quick (link a c d) (a.policy d) t s w j := by
  obtain ⟨iff',quick⟩ := boundary cut.snapshot cut.path limit (noLand (u.sound i) unpaid) w
  exact ⟨iff'.mpr promised,quick.mp (iff'.mpr promised)⟩

theorem scanNoApply (site : u.site i = .scan d) (s : S) :
    applied u d s (i+1) = applied u d s i := by
  rw [applied,applied,u.next]
  simp [World.heads,World.advance,site,Site.wire,Wire.attempt]

structure Crossing (u : Run a) (c d : D) (s : S) (token n i : Nat) (fs : List Global) : Prop where
  inside : i < n
  site : u.site i = .scan d
  zero : issued u d s i = 0
  issuedNow : 2 ≤ issued u d s (i+1)
  pending : applied u d s (i+1) = 0 ∧ ((u.state (i+1)).wire d s).grants ≠ []
  still : ((u.state (i+1)).tx s).packed token = false ∧ ¬ covered (u.state (i+1)) d s 4
  change : ∃ p f q xs rest, Coupled u c d i p f ∧ Coupled u c d (i+1) q (f ++ xs) ∧
    fs = f ++ xs ++ rest ∧
    ∀ w, (¬May (link a c d) (a.policy d) p s w 4) ∧
      (¬Quick (link a c d) (a.policy d) p s w 4) ∧
      May (link a c d) (a.policy d) q s w 4 ∧ Quick (link a c d) (a.policy d) q s w 4

theorem Coupled.crossing (h : Coupled u c d n t fs) (done : Complete a (u.cut n))
    {token : Nat} (hit : token ∈ a.tokens d s) (ticket : a.ticket d s token = 4) :
    ∃ i, Crossing u c d s token n i fs := by
  have total : 4 < a.total d s := ticket ▸ a.ticket_lt hit
  have headroom : a.total d s ≤ applied u d s n + 4 := (done.links d s).2.2.2.2
  have enough : applied u d s n ≤ issued u d s n := ((u.sound n).wire d s).grants.bound
  have zero : issued u d s 0 = 0 := by rw [issued,h.init]; rfl
  obtain ⟨i,hi,old,new⟩ := find zero (show 0 < issued u d s n by omega)
  have before : issued u d s i = 0 := Nat.eq_zero_of_le_zero old
  have rise : At (issued u d s) i (issued u d s (i+1)) :=
    ⟨Nat.lt_of_le_of_lt old new,rfl⟩
  have site := (close u d s rise).1
  have threshold := (close u d s rise).2.2.2.2
  have prev : applied u d s i ≤ issued u d s i := ((u.sound i).wire d s).grants.bound
  have pending : applied u d s (i+1) = 0 := by rw [scanNoApply site]; omega
  have grants := ((u.sound (i+1)).wire d s).grants
  obtain ⟨m,tail,mem,_⟩ := grants.available (show applied u d s (i+1) < issued u d s (i+1) by omega)
  obtain ⟨p,f,q,xs,rest,left,steps,labs,right,_,eq⟩ := h.attempt hi
  have next := Coupled.more left steps right labs
  refine ⟨i,hi,site,before,by omega,⟨pending,by rw [mem]; simp⟩,⟨noPack hit ?_,noLand (u.sound _) ?_⟩,
    p,f,q,xs,rest,left,next,eq,?_⟩
  · omega
  · omega
  intro w
  obtain ⟨neg,fast⟩ := denied left total (by omega) w
  exact ⟨neg,fast,available next total (by omega) (by omega) w⟩

#assert_proof_axioms denied
#assert_proof_axioms available
#assert_proof_axioms Coupled.crossing
end Q1.Progress.CreditBridge.Lift
