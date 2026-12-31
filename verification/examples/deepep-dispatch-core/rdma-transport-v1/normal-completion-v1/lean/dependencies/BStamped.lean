import BRowJoin

/-! Attach a frame invoice to the B stamp, including its actual last
read and all its reader decisions. Lock acquisition is taken from the
native Installation with a free predecessor. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {c d : D} {s : S} {u : Run (B.slice c)}
  {x : Stamp} {q j n : Nat} {fs : List Lift.Global} {t : Lift.P}

def InvoiceAt (u : Run (B.slice c)) (d : D) (s : S) (q : Nat)
    (x : Stamp) (f : List Lift.Global) (p : Lift.P) :=
  let w := Input.warp x.token
  let g := CreditBridge.spec (B.slice c) c d s
  let frames := Lift.col s f
  ∃ bill l m i, ForwardCredit.Origin g frames w ((p.input s).cache w) bill l m i ∧
    bill.post.head = x.amount ∧ q < x.amount ∧ bill.pre.head + 2 ≤ x.amount ∧
    Lift.During u c d x.issue f l.val ∧ Lift.During u c d x.apply f m.val ∧
    Lift.During u c d x.read f i.val ∧ ∀ r, JoinedBallot u c d s r f q x.amount x.issue l

theorem atPayment (e : Epoch B c u d s j n x) (lt : q < j) (slot : q%4 = j%4)
    (pay : Lift.Invoice u c d s fs t (Input.warp x.token) q x.amount x.issue x.apply x.read) :
    InvoiceAt (B := B) (c := c) u d s q x fs t := by
  obtain ⟨bill,l,m,i,origin,head,less,step,issue,arrive,read,all⟩ := pay
  refine ⟨bill,l,m,i,origin,head,less,step,issue,arrive,read,?_⟩
  intro r
  have rows := e.paid.bill.rows q (by rwa [e.original.ticket]) (by rwa [e.original.ticket])
  obtain ⟨p,b,a,h,z,k,row⟩ := rows.2.2.2 r
  exact joinRow row less (all r)

structure Aligned (B : Launch) (c : D) (u : Run (B.slice c)) (d : D) (s : S)
    (n j q : Nat) (x : Stamp) (fs : List Lift.Global) : Prop where
  epoch : Epoch B c u d s j n x
  old : q < j
  slot : q%4 = j%4
  landing : Lift.Timeline u c d s n x.mark j q fs
  permits : CreditBridge.Authority u d s x.token x.pack q
  paid : Lift.NativeTimes u d s (Input.warp x.token) q x.issue x.apply x.read x.pack x.mark x.amount
  cached : x.amount = cache u d s x.token (x.pack+1)
  write : ∃ p f act z, Lift.Occurs u c d x.mark s fs p f act z ∧
    ForwardCredit.Pipeline.joint act s = .land (Input.warp x.token) j ∧
    InvoiceAt (B := B) (c := c) u d s q x f p

theorem align (e : Epoch B c u d s j n x) (path : Lift.Coupled u c d n t fs)
    (lt : q < j) (slot : q%4 = j%4) : Aligned B c u d s n j q x fs := by
  have times := path.timelineAt e.marked e.installed.marked.fresh lt slot
  obtain ⟨token,charge,pay,read,pack,lock,amt,idx,_,_,_,_,_,auth,whenAt,
    v,f,act,z,occ,hit,bill⟩ := times.2
  have key := ticketUnique auth.token e.installed.token (idx.trans e.installed.identity.symm)
  subst token
  have packed := packUnique auth.pack e.installed.pack
  subst pack
  obtain ⟨one,two,three,four,eq⟩ := sameBill e.paid.bill whenAt
  subst charge pay read amt
  exact ⟨e,lt,slot,times,auth,whenAt,eq,v,f,act,z,occ,hit,atPayment e lt slot bill⟩

theorem Aligned.done (h : Aligned B c u d s n j q x fs)
    (path : Lift.Coupled u c d n t fs) (done : Complete (B.slice c) (u.cut n)) :
    ∀ r, Lift.Generations u c d s r n x.mark j q fs := path.generations done h.landing.1

#assert_proof_axioms atPayment
#assert_proof_axioms align
#assert_proof_axioms Aligned.done
end Q1.Progress.Native.Joint.Mapping
