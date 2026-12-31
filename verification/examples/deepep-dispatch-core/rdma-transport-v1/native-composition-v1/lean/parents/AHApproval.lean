import AHOccurrence

/-! The F2 landing and B lock release have one channel, source, ticket
and warp. The actual last sampled value identifies a unique issue in
both histories. Physical read-from is not inferred from equality. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

open Extra.Fifo (At Cross)
open ForwardCredit.Pipeline (toJoint toPair)
open ForwardCredit.Joint (takeColumn)
open ForwardCredit (Origin Vote)
variable {n j q token b k : Nat} {w : W} {r : R}


abbrev priorFrames (s : S) (f : List Global) := (f.map toJoint).map (takeColumn s)

def Authorized (a : Input) (c d : D) (s : S) (f : List Global)
    (p : P) (w : W) (q amount : Nat) :=
  let g := spec a c d s
  let xs := priorFrames s f
  ∃ x l m j, Origin g xs w ((p.input s).cache w) x l m j ∧ x.post.head = amount ∧
    q < amount ∧ x.pre.head + 2 ≤ amount ∧ ∀ r, ∃ k b, Vote g (xs.take l.val) r amount k b

structure ActualPayment (u : Run a) (d : D) (s : S) (q read amount : Nat) : Prop where
  positive : q < amount
  source : ∃ i b, i < b ∧ b < read ∧
    At (applied u d s) b amount ∧ u.site b = .apply d s ∧
    At (issued u d s) i amount ∧ u.site i = .scan d ∧ issued u d s i + 2 ≤ amount ∧
    (∀ k, At (issued u d s) k amount → k = i) ∧
    ∀ r, Support u d s r q i amount

theorem exactPayment (ok : ReadAt u d i)
    (ask : Sampled u d s w i k) (h : Paid u d s q i k) :
    ActualPayment u d s q i k := by
  obtain ⟨z,le,eq⟩ := ok.credit s w ask.1
  rw [ask.2.2.1] at eq
  obtain ⟨l,b,m,lo,hi,small,cross,ap,applyAt,commit,scanAt,threshold,unique,_,supports⟩ := h.receipt
  have inside : b < z := by
    apply Nat.lt_of_not_ge
    intro no
    have earlier : applied u d s z ≤ applied u d s b :=
      ((u.grows no).link d s).applied
    have low := cross.1
    have pos := h.positive
    omega
  have later : applied u d s (b+1) ≤ applied u d s z := ((u.grows inside).link d s).applied
  have mk : m = k := Nat.le_antisymm (by rw [←ap.2,←eq]; exact later) small
  subst m
  exact ⟨h.positive,l,b,lo,hi,ap,applyAt,commit,scanAt,threshold,unique,supports⟩

theorem f2Paid (occ : Occurs u c d i s fs v xs o t)
    (f : Fields d s (u.state i) (v.input s)) (event : .land w j ∈ tags s o)
    (old : q < j) (slot : q % 4 = j % 4) :
    Authorized a c d s xs v w q (observed u d s w i) := by
  obtain ⟨x,l,m,r,record,gt,inc,votes⟩ :=
    ForwardCredit.Pipeline.landing (layout a c d) occ.2.1 occ.2.2.1 (src := s)
      (asLand event) old slot
  have amount : x.post.head = observed u d s w i := record.amount.symm.trans (f.cache w)
  refine ⟨x,l,m,r,record,amount,?_⟩
  rw [←amount]
  exact ⟨gt,inc,votes⟩

structure Landing (u : Run a) (c d : D) (s : S) (n i j q : Nat) (fs : List Global) : Prop where
  time : i < n
  installed : Installed u d s i j
  reuse : q < j ∧ q % 4 = j % 4 ∧ q / 4 < j / 4
  joined : ∃ t pack lock read amount, let w := Input.warp t
    read ≤ pack ∧ pack < lock ∧ lock < i ∧ a.ticket d s t = j ∧
    u.site lock = .mark s t d ∧ (∀ k, lock < k → k ≤ i → Hold u d s k j) ∧
    u.site i = .mark s t d ∧ Authority u d s t pack q ∧
    Sampled u d s w read amount ∧ (∀ k, read < k → k ≤ i → observed u d s w k = amount) ∧
    ActualPayment u d s q read amount ∧
    ∃ p f act z, Occurs u c d i s fs p f act z ∧ joint act s = .land w j ∧
      (p.input s).observed w = amount ∧ Authorized a c d s f p w q amount

theorem Coupled.authorized (h : Coupled u c d n t fs) (ok : Reads u d n) (lt : i < n)
    (mark : Mark u d s i j) (old : q < j) (slot : q % 4 = j % 4) :
    Landing u c d s n i j q fs := by
  have installed := (safe u h.init n).marking i lt d s j mark
  obtain ⟨token,l,p,early,prior,_,ticket,_,_,lock,_,holds,site,kept,all⟩ := installed.joined
  have auth := all q old slot
  obtain ⟨read,k,byPack,sample,_,keep,payment⟩ := auth.history
  have actual := exactPayment (ok read (by omega)) sample payment
  have known (x : Nat) (lo : read < x) (hi : x ≤ i) :
      observed u d s (Input.warp token) x = k := by
    by_cases prev : x ≤ p+1
    · exact keep _ lo prev
    rw [kept _ (by omega) hi]
    exact keep _ (by omega) (Nat.le_refl _)
  obtain ⟨v,f,op,z,occ,exactAt,found⟩ := h.locate lt (expectLand mark site ticket)
  have grant := f2Paid occ exactAt found old slot
  have amt := known i (by omega) (Nat.le_refl _)
  rw [amt] at grant
  exact ⟨lt,installed,⟨old,slot,(sameSlot old slot).2⟩,token,p,l,read,k,byPack,early,prior,
    ticket,lock,holds,site,auth,sample,known,actual,v,f,op,z,occ,asLand found,
    (exactAt.cache _).trans amt,grant⟩

#assert_proof_axioms exactPayment
#assert_proof_axioms Coupled.authorized
#print axioms Coupled.authorized
end Q1.Progress.CreditBridge.Lift
