import AHReadTime

/-! A single bill, its F2 commit/application/cache timestamps, and the
three corresponding B attempts. The local clocks may be shorter (idle
attempts) or longer (several microsteps); their numeric equality is not
assumed. Every frame below is in the prefix immediately before landing. -/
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


variable {pack mark claim charge pay read amount token : Nat}

theorem Occurs.payTime (occ : Occurs u c d mark s fs v xs o t)
    {bill : Issue} {l m j : Fin (col s xs).length}
    (origin : Origin (spec a c d s) (col s xs) w ((v.input s).cache w) bill l m j)
    (adv : bill.pre.head < bill.post.head)
    (lo : charge < mark) (hi : pay < mark)
    (commit : At (issued u d s) charge bill.post.head) (applyAt : At (applied u d s) pay bill.post.head) :
    During u c d charge xs l.val ∧ During u c d pay xs m.val := by
  obtain ⟨⟨p,f,ys,old,_,_,eq⟩,path,_⟩ := occ
  subst xs
  obtain ⟨a,b⟩ := paymentTime old path origin adv lo hi commit applyAt
  exact ⟨a.append ys,b.append ys⟩

structure NativeTimes (u : Run a) (d : D) (s : S) (w : W) (q : Nat)
    (charge pay read pack mark amount : Nat) : Prop where
  order : charge < pay ∧ pay < read ∧ read ≤ pack ∧ pack < mark
  commit : At (issued u d s) charge amount ∧ u.site charge = .scan d
  arrival : At (applied u d s) pay amount ∧ u.site pay = .apply d s
  poll : Sampled u d s w read amount
  last : ∀ j, read < j → j < mark → ¬ Request u d s w j
  unique : ∀ i, At (issued u d s) i amount → i = charge
  support : ∀ r, Support u d s r q charge amount

def TimedBill (u : Run a) (c d : D) (s : S) (f : List Global) (p : P)
    (w : W) (q amount charge pay read : Nat) :=
  let g := spec a c d s
  let frames := col s f
  ∃ bill l m j, Origin g frames w ((p.input s).cache w) bill l m j ∧
    bill.post.head = amount ∧ q < amount ∧ bill.pre.head + 2 ≤ amount ∧
    (∀ r, ∃ k b, Vote g (frames.take l.val) r amount k b) ∧
    During u c d charge f l.val ∧ During u c d pay f m.val ∧ During u c d read f j.val

theorem alignBill (occ : Occurs u c d mark s fs v xs o t)
    (ack : NativeTimes u d s w q charge pay read pack mark amount)
    (paid : Authorized a c d s xs v w q amount) :
    TimedBill u c d s xs v w q amount charge pay read := by
  have sameColumn : priorFrames s xs = col s xs := by
    rw [priorFrames,List.map_map]; rfl
  unfold Authorized at paid
  rw [sameColumn] at paid
  obtain ⟨bill,l,m,j,origin,eq,covered,threshold,votes⟩ := paid
  obtain ⟨lt,appliedAt,early,prior⟩ := ack.order
  have inc : bill.pre.head < bill.post.head := by omega
  have commit : At (issued u d s) charge bill.post.head := eq.symm ▸ ack.commit.1
  have applyAt : At (applied u d s) pay bill.post.head := eq.symm ▸ ack.arrival.1
  obtain ⟨a,b⟩ := occ.payTime origin inc (by omega) (by omega) commit applyAt
  have same := occ.readTime (by omega : read < mark) ack.poll.1 ack.last origin.cached
  exact ⟨bill,l,m,j,origin,eq,covered,threshold,votes,a,b,same⟩

def TimedLanding (u : Run a) (c d : D) (s : S) (n i j q : Nat) (fs : List Global) :=
  Landing u c d s n i j q fs ∧
  ∃ token charge pay read pack lock amount, let w := Input.warp token
    a.ticket d s token = j ∧ pack < lock ∧ lock < i ∧ u.site lock = .mark s token d ∧
    (∀ k, lock < k → k ≤ i → Hold u d s k j) ∧ u.site i = .mark s token d ∧
    Authority u d s token pack q ∧ NativeTimes u d s w q charge pay read pack i amount ∧
    ∃ p f act z, Occurs u c d i s fs p f act z ∧ joint act s = .land w j ∧
      TimedBill u c d s f p w q amount charge pay read

theorem timed (path : Coupled u c d n t fs) (land : Landing u c d s n i j q fs) :
    TimedLanding u c d s n i j q fs := by
  obtain ⟨token,pack,lock,obs,k,le,early,prior,ticket,grab,held,site,auth,_,stay,_,
    p,f,act,z,occ,write,_,paid⟩ := land.joined
  obtain ⟨read,amount,small,sample,latest,atPack,up⟩ := auth.history
  have eq := (atPack (pack+1) (by omega) (Nat.le_refl _)).symm.trans
    (stay (pack+1) (by omega) (by omega))
  subst amount
  have hi := land.time
  obtain ⟨charge,pay,lo,lt,arrival,payAt,commit,issue,_,unique,support⟩ :=
    (exactPayment (path.reads read (by omega)) sample up).source
  have mark : Mark u d s i (a.ticket d s token) := ticket.symm ▸ land.installed.fresh
  have native : NativeTimes u d s (Input.warp token) q charge pay read pack i k :=
    ⟨⟨lo,lt,small,by omega⟩,⟨commit,issue⟩,⟨arrival,payAt⟩,sample,lastRequest mark auth latest,
      unique,support⟩
  exact ⟨land,token,charge,pay,read,pack,lock,k,ticket,early,prior,grab,held,site,auth,native,
    p,f,act,z,occ,write,alignBill occ native paid⟩

#assert_proof_axioms alignBill
#assert_proof_axioms timed
#print axioms timed
end Q1.Progress.CreditBridge.Lift
