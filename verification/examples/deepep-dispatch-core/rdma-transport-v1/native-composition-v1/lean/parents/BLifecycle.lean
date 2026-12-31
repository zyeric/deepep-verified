import BIdentity

/-! Recover both generations of a real reuse. Submission and publication
belong to the transport and are shared by all rows. Per-row times may differ. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {c : D} {u : Run (B.slice c)} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z b e f N : Nat}

theorem sameTransport {a : Input} {w : Run a} {r' : R}
    (x : Sequence w d s r q j p l b e z)
    {j' p' l' b' e' z' : Nat} (y : Sequence w d s r' q j' p' l' b' e' z') :
    p = p' ∧ l = l' := by
  have posted := y.uniquePost l x.covers
  subst l'
  exact ⟨y.uniqueSubmit _ x.endpoint,rfl⟩

structure Prior (B : Launch) (c : D) (u : Run (B.slice c)) (d : D) (s : S)
    (q j m t n h f p l : Nat) : Prop where
  identity : Token B c d s t q
  install : Installation u d s q t n h f
  before : f < p
  rows : ∀ r, ∃ b e z k, Ballot u d s r q m j p l b e z k

theorem earlier (cold : u.state 0 = World.initial (B.slice c))
    (all : ∀ r, ∃ p l b e z k, Ballot u d s r q m j p l b e z k) :
    ∃ t n h f p l, Prior B c u d s q j m t n h f p l := by
  obtain ⟨p,l,b,e,z,k,row⟩ := all 0
  obtain ⟨t,n,h,f,lt,old⟩ := beforeSubmit cold row.path
  refine ⟨t,n,h,f,p,l,token old.token old.identity,old,lt,?_⟩
  intro r
  obtain ⟨p',l',b',e',z',k',path⟩ := all r
  obtain ⟨rfl,rfl⟩ := sameTransport row.path path.path
  exact ⟨_,_,_,_,path⟩

theorem Prior.unique (x : Prior B c u d s q j m t n h f p l)
    {j' m' t' n' h' f' p' l' : Nat} (y : Prior B c u d s q j' m' t' n' h' f' p' l') :
    t = t' ∧ n = n' ∧ h = h' ∧ f = f' ∧ p = p' ∧ l = l' := by
  obtain ⟨a,b,c,e⟩ := x.install.unique y.install
  obtain ⟨_,_,_,_,row⟩ := x.rows 0
  obtain ⟨_,_,_,_,other⟩ := y.rows 0
  exact ⟨a,b,c,e,sameTransport row.path other.path⟩

structure Permitted (B : Launch) (c : D) (u : Run (B.slice c)) (d : D) (s : S)
    (t n j i h v m : Nat) : Prop where
  token : Token B c d s t ((B.slice c).ticket d s t)
  bill : Receipt u d s t n j i h v m
  earlier : ∀ q, q < (B.slice c).ticket d s t → q%4 = (B.slice c).ticket d s t%4 →
    ∃ prev start lock release submit deliver,
      prev < t ∧ Prior B c u d s q j m prev start lock release submit deliver

theorem permitted (cold : u.state 0 = World.initial (B.slice c))
    (bill : Receipt u d s t n j i h v m) : Permitted B c u d s t n j i h v m := by
  have hit := bill.actual.ticket
  refine ⟨token hit rfl,bill,?_⟩
  intro q old slot
  obtain ⟨prev,start,lock,release,submit,deliver,path⟩ :=
    earlier cold (bill.rows q old slot).2.2.2
  obtain ⟨x,inList,smaller,eq⟩ := (B.slice c).earlier hit old
  have same := ticketUnique path.identity.hit inList (path.identity.ticket.trans eq.symm)
  exact ⟨prev,start,lock,release,submit,deliver,by omega,path⟩

structure VerifiedTicket (B : Launch) (c : D) (u : Run (B.slice c)) (d : D) (s : S)
    (q N : Nat) : Prop where
  history : ∃ t n k f, f < N ∧ Token B c d s t q ∧ Installation u d s q t n k f ∧
    (4 ≤ q → ∃ j i h v m, Permitted B c u d s t n j i h v m)

theorem atBitmap (cold : u.state 0 = World.initial (B.slice c))
    (safe : CreditBridge.HistorySafe u N) (on : CreditBridge.covered (u.state N) d s q) :
    VerifiedTicket B c u d s q N := by
  obtain ⟨t,n,k,f,lt,path⟩ := installed cold safe on
  refine ⟨t,n,k,f,lt,token path.token path.identity,path,fun big => ?_⟩
  obtain ⟨j,i,h,v,m,bill⟩ := path.wrapped big
  exact ⟨_,_,_,_,_,permitted cold bill⟩

theorem delivered {w : Pair.Trace B} (cold : w.state 0 = Pair.initial B)
    (finished : w.Finished N) (c d s) (q) (inRange : q < (B.slice c).total d s) :
    VerifiedTicket B c (w.channel c) d s q N := by
  have eq : (w.state N c).ready d s = (B.slice c).total d s := ((finished.complete c).links d s).1
  have present : q < (w.state N c).ready d s := by rwa [eq]
  have safe := CreditBridge.traceSafe w cold N c
  exact atBitmap (coldChannel w cold c) safe ((safe.here.bitmap d s q).mp present q (Nat.le_refl _))

#assert_proof_axioms sameTransport
#assert_proof_axioms earlier
#assert_proof_axioms Prior.unique
#assert_proof_axioms permitted
#assert_proof_axioms atBitmap
#assert_proof_axioms delivered
end Q1.Progress.Native.Joint
