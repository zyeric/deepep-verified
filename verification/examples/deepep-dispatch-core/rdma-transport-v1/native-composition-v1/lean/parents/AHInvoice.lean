import AHBallot

/-! Same bill, every row. An access, vote, close, application and poll
are located on the original attempt clock and the original frames.
Idle microsteps need not have a unique inverse. -/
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


variable {charge pay read amount : Nat}

theorem During.unique (a : During u c d i fs k) (z : During u c d j fs k)
    (observed : LabelAt s fs k b) : i = j :=
  Nat.le_antisymm (a.order z observed (Nat.le_refl _)) (z.order a observed (Nat.le_refl _))

def Invoice (u : Run a) (c d : D) (s : S) (f : List Global) (p : P)
    (w : W) (q amount charge pay read : Nat) :=
  let g := spec a c d s
  let frames := col s f
  ∃ bill l m j, Origin g frames w ((p.input s).cache w) bill l m j ∧
    bill.post.head = amount ∧ q < amount ∧ bill.pre.head + 2 ≤ amount ∧
    During u c d charge f l.val ∧ During u c d pay f m.val ∧ During u c d read f j.val ∧
    ∀ r, Ballot u c d s r f charge amount l

theorem Occurs.invoice (occ : Occurs u c d i s fs v xs o t)
    (early : charge < i) (adv : At (issued u d s) charge amount)
    (paid : TimedBill u c d s xs v w q amount charge pay read) :
    Invoice u c d s xs v w q amount charge pay read := by
  obtain ⟨bill,l,m,j,origin,amt,le,threshold,votes,committed,arrived,seen⟩ := paid
  refine ⟨bill,l,m,j,origin,amt,le,threshold,committed,arrived,seen,?_⟩
  intro r
  obtain ⟨k,z,choice⟩ := votes r
  exact occ.ballot early adv committed origin.commit choice

def Timeline (u : Run a) (c d : D) (s : S) (n i j q : Nat) (fs : List Global) :=
  Landing u c d s n i j q fs ∧
  ∃ token charge pay read pack lock amount, let w := Input.warp token
    a.ticket d s token = j ∧ pack < lock ∧ lock < i ∧ u.site lock = .mark s token d ∧
    (∀ k, lock < k → k ≤ i → Hold u d s k j) ∧ u.site i = .mark s token d ∧
    Authority u d s token pack q ∧ NativeTimes u d s w q charge pay read pack i amount ∧
    ∃ p f act z, Occurs u c d i s fs p f act z ∧ joint act s = .land w j ∧
      Invoice u c d s f p w q amount charge pay read

theorem timeline (path : Coupled u c d n t fs) (land : Landing u c d s n i j q fs) :
    Timeline u c d s n i j q fs := by
  obtain ⟨_,token,h,a,l,p,k,m,eq,lt,lo,site,held,hit,auth,times,
    v,f,act,z,occ,write,paid⟩ := timed path land
  obtain ⟨one,two,three,four⟩ := times.order
  exact ⟨land,token,h,a,l,p,k,m,eq,lt,lo,site,held,hit,auth,times,
    v,f,act,z,occ,write,occ.invoice (by omega) times.commit.1 paid⟩

theorem Coupled.timelineAt (path : Coupled u c d n t fs)
    (prior : i < n) (mark : Mark u d s i j) (old : q < j) (slot : q%4 = j%4) :
    Timeline u c d s n i j q fs := timeline path (path.authorized path.reads prior mark old slot)

theorem Coupled.allTimelines (path : Coupled u c d n t fs)
    (done : Complete a (u.cut n)) (s : S) (limit : j < a.total d s)
    (old : q < j) (slot : q%4 = j%4) :
    ∃ i, Timeline u c d s n i j q fs ∧ ∀ r, Generations u c d s r n i j q fs := by
  obtain ⟨i,land⟩ := path.result path.reads done s limit old slot
  exact ⟨i,timeline path land,path.generations done land⟩

#assert_proof_axioms During.unique
#assert_proof_axioms timeline
#assert_proof_axioms Coupled.allTimelines
#print axioms timeline
end Q1.Progress.CreditBridge.Lift
