import AHSameBill

/-! Select the bill for the most recent previous use of a residue.
All still older generations on that residue are covered by this one
authorization, irrespective of mask equality or the number of wraps. -/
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


def Reuses (q j : Nat) := q < j ∧ q%4 = j%4

def AllOld (u : Run a) (c d : D) (s : S) (n i j : Nat) (fs : List Global) :=
  4 ≤ j ∧ i < n ∧ Installed u d s i j ∧
  ∃ token charge pay read pack lock amount, let w := Input.warp token
    a.ticket d s token = j ∧ pack < lock ∧ lock < i ∧ u.site lock = .mark s token d ∧
    (∀ k, lock < k → k ≤ i → Hold u d s k j) ∧ u.site i = .mark s token d ∧
    ∃ p f act z, Occurs u c d i s fs p f act z ∧ joint act s = .land w j ∧
      OneBill u c d s f p w (j-4) amount charge pay read ∧
      ∀ q, Reuses q j →
        q < amount ∧ q/4 < j/4 ∧ Authority u d s token pack q ∧
        NativeTimes u d s w q charge pay read pack i amount ∧
        ∀ r, Finished u d s r q i

theorem Coupled.allOld (path : Coupled u c d n t fs) (prior : i < n)
    (mark : Mark u d s i j) (wrap : 4 ≤ j) : AllOld u c d s n i j fs := by
  obtain ⟨land,token,h,y,l,p,k,m,eq,lt,lo,site,held,hit,auth,times,
    v,f,act,z,occ,write,bill⟩ := path.detailAt prior mark (q := j-4) (by omega) (by omega)
  refine ⟨wrap,prior,land.installed,token,h,y,l,p,k,m,eq,lt,lo,site,held,hit,
    v,f,act,z,occ,write,bill,?_⟩
  rintro q ⟨old,slot⟩
  have bound : j-4 < m := by obtain ⟨_,_,_,_,_,_,high,_⟩ := bill; exact high
  have high : q < m := by have := (sameSlot old slot).1; omega
  have paid := CreditBridge.authorized u d s path.init auth.pack auth.token
    (q := q) (by rw [eq]; exact old) (by rw [eq]; exact slot)
  exact ⟨high,(sameSlot old slot).2,paid,
    ⟨times.order,times.commit,times.arrival,times.poll,times.last,times.unique,
      support u d s path.init times.commit.1 high⟩,
    (path.authorized path.reads prior mark old slot).before⟩

theorem Completed.allOld (ok : Completed u c d n t fs)
    (limit : j < a.total d s) (wrap : 4 ≤ j) :
    ∃ i, AllOld u c d s n i j fs ∧ ∀ q, Reuses q j → ∀ r, Generations u c d s r n i j q fs := by
  obtain ⟨i,detail,_⟩ := Completed.all ok limit (q := j-4) (by omega) (by omega)
  have mark := detail.1.installed.fresh
  have early := detail.1.time
  exact ⟨i,ok.1.allOld early mark wrap,fun q old =>
    ok.1.generations ok.2.1 (ok.1.authorized ok.1.reads early mark old.1 old.2)⟩

#assert_proof_axioms Coupled.allOld
#assert_proof_axioms Completed.allOld
end Q1.Progress.CreditBridge.Lift
