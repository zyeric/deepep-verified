import ECExport

/-! Enter by the absolute ticket in one source's stream. A receiver
position, original token and row must be recovered, not supplied.
All data and return paths use the one given external execution. -/
namespace EveningC
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (F Use XWord)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S} {r : R} {n q : Nat}
  {a : Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A} {x y : Row v d n}

def Taken (v : Pair.Trace B) (d : D) (n : Nat) (c : D) (s : S) (r : R) (q : Nat) :=
  ∃ j i, Copy (v.channel c) d r s q j i ∧ j < taken (v.channel c) d r n

structure Identifies (x : Row v d n) (c : D) (s : S) (r : R) (q : Nat) : Prop where
  channel : x.item.point.channel = c
  sender : x.item.source = s
  reader : x.r = r
  absolute : x.item.ticket = q

theorem Identifies.copy (h : Identifies x c s r q) :
    Copy (v.channel c) d r s q x.item.point.index x.item.clock := by
  have action := x.actual.action
  rwa [h.channel,h.reader,h.sender,h.absolute] at action

theorem Identifies.unique (l : Identifies x c s r q) (h : Identifies y c s r q) : x = y :=
  sameEntry (l.channel.trans h.channel.symm) (l.reader.trans h.reader.symm)
    (l.copy.sameInput h.copy).2

theorem Identifies.present (h : Identifies x c s r q) : Taken v d n c s r q := by
  refine ⟨_,_,h.copy,?_⟩
  have lt : x.item.point.index < taken (v.channel x.item.point.channel) d x.r n := x.actual.consumed
  rwa [h.channel,h.reader] at lt

theorem takenAtDone (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    Taken v d n c s r q ↔
      q < (B.slice c).total d s ∧ ((B.slice c).cfg d r).routed s q = true := by
  constructor
  · rintro ⟨_,_,copy,_⟩
    exact ⟨copy.range,copy.hit⟩
  rintro ⟨lt,on⟩
  have below : q < chose (v.channel c) d r s n := by
    rw [decidedAll _ (done c)]
    exact lt
  obtain ⟨i,hi,_,route⟩ := decision (congrFun cold c) below
  rcases route with ⟨off,_⟩|⟨_,copy⟩
  · exact (Bool.false_ne_true (off.symm.trans on)).elim
  refine ⟨_,i,copy,?_⟩
  have final : taken (v.channel c) d r n = (B.slice c).rows d r := ((done c).windows d r).2.1
  rw [final]
  exact Nat.lt_of_lt_of_le copy.output.2
    (Nat.le_trans (issuedMono (v.channel c) d r _ _ hi)
      (Forward.tail_bound (((v.channel c).sound n).endp d r).reached))

/-- Exactly one result for this reader. The pack event may be shared.
A different reader selects its own private buffer and peer generation. -/
structure Audit (cold : v.state 0 = Pair.initial B) (a : Bytes B d) (P : Program E A Nat)
    (X : Execution E Nat) (m : Direct.Map v d n E A) (w : Gear v d n E A)
    (x : Row v d n) : Prop where
  entry : Delivered cold a P X m x
  operands : ∀ u, Passage a P X m w x u
  bits : ∀ b, Hidden a P X m w x b
  fetch : ∀ f, Read P X (m.read x (.output f)) (m.writer x (.output f)) (a.value x f)
  depends : ∀ f g, Fields.needs f g → X.cause (m.writer x (.rdma g)) (m.read x (.output f))
  reuseIn : ∀ y : Row v d n, x.item.point.channel = y.item.point.channel →
    x.item.source = y.item.source → x.item.ticket < y.item.ticket →
    x.item.ticket%4 = y.item.ticket%4 →
    x.item.ticket/4 < y.item.ticket/4 ∧
      ∀ u : Use, Returned P X (m.writer x (.rdma u.field)) (m.read x (.rdma u.field))
        (m.writer y (.rdma u.field))
  reuseOut : ∀ y : Row v d n, Owner x y → x.item.point.index < y.item.point.index →
    (∀ f, Returned P X (w.fill x f) (w.pull x f) (w.fill y f)) ∧
    (∀ b, Returned P X (m.writer x (.tile b)) (m.read x (.tile b)) (m.writer y (.tile b))) ∧
    (x.item.point.index%4 = y.item.point.index%4 →
      x.item.point.index/4 < y.item.point.index/4 ∧
      ∀ u, Returned P X (m.writer x (.slot u)) (m.read x (.slot u)) (m.writer y (.slot u)))

namespace Provider
variable (h : Provider v n a P X m w)
include h

theorem audit (x : Row v d n) : Audit h.flight.cold a P X m w x := by
  obtain ⟨i,l⟩ := line h.flight.cold x.actual
  refine ⟨h.binding.prefix x,h.passage x,h.hidden x,h.answer x,Fields.dependency h x,?_,?_⟩
  · intro y ch s old slot
    obtain ⟨j,z⟩ := line h.flight.cold y.actual
    have get := h.rdmaReturn (x := x) (y := y) l z ch s old slot
    exact ⟨(get (.x 0)).2.1,fun u => (get u).2.2⟩
  intro y owner old
  obtain ⟨j,z⟩ := line h.flight.cold y.actual
  have inside := h.privateReturn l z owner old
  refine ⟨?_,h.tileReturn owner old,?_⟩
  · intro f
    cases f with
    | x b => exact (inside (.x b)).2.2
    | domain => exact (inside (.domain 0)).2.2
    | mask => exact (inside (.mask 0)).2.2
    | idx k => exact (inside (.idx k)).2.2
    | weight k => exact (inside (.weight k)).2.2
  intro slot
  have get := h.peerReturn l z owner old slot
  exact ⟨(get (.x 0)).2.1,fun u => (get u).2.2⟩

theorem byTicket (c : D) (s : S) (r : R) (q : Nat) :
    Taken v d n c s r q ↔
    ∃ x : Row v d n, Identifies x c s r q ∧ Audit h.flight.cold a P X m w x ∧
      (∀ y, Identifies y c s r q → y = x) := by
  constructor
  · rintro ⟨j,i,copy,used⟩
    obtain ⟨t,mem,id⟩ := (B.slice c).atTicket copy.range
    let x : Row v d n := ⟨r,⟨⟨c,j⟩,s,q,t,i⟩,mem,id,copy,used⟩
    have named : Identifies x c s r q := ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨x,named,h.audit x,fun _ y => y.unique named⟩
  rintro ⟨_,id,_⟩
  exact id.present

theorem routed (done : Done v n) (c : D) (s : S) (r : R) (q : Nat) :
    q < (B.slice c).total d s ∧ ((B.slice c).cfg d r).routed s q = true ↔
    ∃ x : Row v d n, Identifies x c s r q ∧ Audit h.flight.cold a P X m w x ∧
      (∀ y, Identifies y c s r q → y = x) :=
  (takenAtDone h.flight.cold done).symm.trans (h.byTicket c s r q)

theorem byKey (done : Done v n) (r : R) (s : S) (t : Nat) :
    wants B d r s t ↔
    ∃ e, ∃ z : Actual v d r n e, e.key B = (s,t) ∧ Audit h.flight.cold a P X m w ⟨r,e,z⟩ ∧
      ∀ f, Actual v d r n f → f.key B = (s,t) → f = e := by
  rw [(result h.flight.cold done d r).delivery]
  constructor
  · rintro ⟨e,x,k,u⟩
    exact ⟨e,x,k,h.audit _,u⟩
  rintro ⟨e,x,k,_,u⟩
  exact ⟨e,x,k,u⟩

end Provider

#assert_proof_axioms Identifies.unique
#assert_proof_axioms takenAtDone
#assert_proof_axioms Provider.byTicket
#assert_proof_axioms Provider.routed
#assert_proof_axioms Provider.byKey
#print axioms Provider.byTicket
#print axioms Provider.routed
end EveningC
