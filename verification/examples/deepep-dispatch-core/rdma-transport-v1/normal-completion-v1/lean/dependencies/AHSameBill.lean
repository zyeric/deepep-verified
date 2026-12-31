import AHBeforeVote

/-! Strengthening of the public Timeline. Every row and every old
ticket lying below the same payment use the very same mark, frame
prefix and authorization. Equal masks do not identify generations. -/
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


open N9.ForwarderBatch (Event)
variable {e : Event} {amount read pay charge : Nat}

theorem exclusiveGeneration (live : ForwardCredit.Current (spec a c d s) x q)
    (other : j ≠ q) (slot : j%4 = q%4) : ¬ ForwardCredit.Current (spec a c d s) x j := by
  intro wrong
  rcases Nat.lt_or_gt_of_ne other with lt|gt
  · exact Bool.false_ne_true ((wrong.2 q lt slot).symm.trans live.1)
  exact Bool.false_ne_true ((live.2 j gt slot.symm).symm.trans wrong.1)

theorem UseAt.noAlias {z : Fin (col s xs).length}
    (useHere : UseAt u c d s r xs q i z e) (other : j ≠ q) (slot : j%4 = q%4) :
    ¬present (u.state i) d s j ∧
    ¬ForwardCredit.Current (spec a c d s) ((col s xs).get z).before j := by
  have no := exclusiveGeneration useHere.live other slot
  exact ⟨fun wrong => no (useHere.row.aligned.current wrong c),no⟩

def OneBill (u : Run a) (c d : D) (s : S) (f : List Global) (p : P)
    (w : W) (q amount charge pay read : Nat) :=
  let g := spec a c d s
  let frames := col s f
  ∃ bill l m j, Origin g frames w ((p.input s).cache w) bill l m j ∧
    bill.post.head = amount ∧ q < amount ∧ bill.pre.head + 2 ≤ amount ∧
    During u c d charge f l.val ∧ During u c d pay f m.val ∧ During u c d read f j.val ∧
    ∀ r, Traced u c d s r f charge amount l

theorem Occurs.oneBill (occ : Occurs u c d i s fs v xs o t)
    (early : charge < i) (paid : Invoice u c d s xs v w q amount charge pay read) :
    OneBill u c d s xs v w q amount charge pay read := by
  obtain ⟨bill,l,m,j,origin,amt,le,threshold,committed,arrived,seen,votes⟩ := paid
  exact ⟨bill,l,m,j,origin,amt,le,threshold,committed,arrived,seen,
    fun r => occ.traced early (votes r)⟩

def Detailed (u : Run a) (c d : D) (s : S) (n i j q : Nat) (fs : List Global) :=
  Landing u c d s n i j q fs ∧
  ∃ token charge pay read pack lock amount, let w := Input.warp token
    a.ticket d s token = j ∧ pack < lock ∧ lock < i ∧ u.site lock = .mark s token d ∧
    (∀ k, lock < k → k ≤ i → Hold u d s k j) ∧ u.site i = .mark s token d ∧
    Authority u d s token pack q ∧ NativeTimes u d s w q charge pay read pack i amount ∧
    ∃ p f act z, Occurs u c d i s fs p f act z ∧ joint act s = .land w j ∧
      OneBill u c d s f p w q amount charge pay read

theorem detailed (h : Timeline u c d s n i j q fs) : Detailed u c d s n i j q fs := by
  obtain ⟨land,token,h,a,l,p,k,m,eq,lt,lo,site,held,hit,auth,times,
    v,f,act,z,occ,write,bill⟩ := h
  obtain ⟨one,two,three,four⟩ := times.order
  exact ⟨land,token,h,a,l,p,k,m,eq,lt,lo,site,held,hit,auth,times,
    v,f,act,z,occ,write,occ.oneBill (by omega) bill⟩

theorem Coupled.detailAt (path : Coupled u c d n t fs) (prior : i < n)
    (mark : Mark u d s i j) (old : q < j) (slot : q%4 = j%4) :
    Detailed u c d s n i j q fs := detailed (path.timelineAt prior mark old slot)

theorem Completed.all {n : Nat} (h : Completed u c d n t fs)
    (limit : j < a.total d s) (old : q < j) (slot : q%4 = j%4) :
    ∃ i, Detailed u c d s n i j q fs ∧ ∀ r, Generations u c d s r n i j q fs := by
  obtain ⟨i,timeline,both⟩ := h.2.2.2 s j q limit old slot
  exact ⟨i,detailed timeline,both⟩

#assert_proof_axioms UseAt.noAlias
#assert_proof_axioms detailed
#assert_proof_axioms Coupled.detailAt
#assert_proof_axioms Completed.all
#print axioms detailed
end Q1.Progress.CreditBridge.Lift
