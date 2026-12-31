import ECCombine
import ECReference
import ECReserved
import ECPartial

/-! One execution of both domains with the entire pre-cut landing
read set and all admitted writes. Remove all consumed-only landing accesses and replace them
with the larger projection. Keep the forwarder and receiver legs.
No payload load in this construction reads a duplicate landing cell. -/
namespace EveningC.Whole
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Use)
open CommVerify.EventGraph
open Reuse (Sites LandingLayout Handover LandingWords)
open SerialCut

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {cold : v.state 0 = Pair.initial B} {a : ∀ d, Bytes B d}

abbrev Landing := Reuse.Projection.Op
abbrev Ev (v : Pair.Trace B) (n : Nat) := (D × Landing) ⊕ Reference.Event v n
abbrev Loc := (D × Cell) ⊕ Reference.Addr

def keep : Reference.Addr → Bool
  | .old _ (.rdma ..) => false
  | _ => true

noncomputable def previous (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) :
    Schedule (Ev v n) Loc :=
  combine (fibers (fun d => Reuse.Projection.schedule v n (a d)))
    (trim (Reference.schedule cold n a) keep)

noncomputable def enlarged (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) :
    Ev v n → Access :=
  Sum.elim (fun z => Reuse.Projection.active v z.1 n z.2)
    (trim (Reference.schedule cold n a) keep).access

noncomputable def merged (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) :=
  SerialCut.replace (previous cold n a) (enlarged cold n a)

theorem trailing (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) :
    Tail (previous cold n a) (enlarged cold n a) :=
  Tail.addRight (Tail.inFibers (fun d => Reuse.Projection.enlarged cold n (a d)))
    ((Reference.valid cold a n).trimmed keep)

theorem valid (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) :
    Consistent (program (merged cold n a)) (execution (merged cold n a)) :=
  (trailing cold n a).consistentAt

theorem allReads {X : Execution (Ev v n) Nat} (ok : Consistent (program (merged cold n a)) X) {r : Ev v n}
    (read : (program (merged cold n a)).access r = .read) :
    X.readsFrom r = (execution (previous cold n a)).readsFrom r ∧
    X.readValue r = (execution (previous cold n a)).readValue r :=
  (trailing cold n a).all ok read

def cellAt (d : D) : Cell → Loc
  | .rdma c s u f => .inl (d,.rdma c s u f)
  | t => .inr (.old d t)

def mapping (v : Pair.Trace B) (d : D) (n : Nat) : Direct.Map v d n (Ev v n) Loc where
  addr := cellAt d
  write
    | .rdma c s _ f, q => .inl (d,.put c s q f)
    | t,q => .inr ((Reference.mapping v d n).write t q)
  read
    | x,.rdma f => .inl (d,.get x.item.point.channel x.item.source x.r x.item.ticket
        .copy x.item.clock f)
    | x,t => .inr ((Reference.mapping v d n).read x t)

def gear (v : Pair.Trace B) (d : D) (n : Nat) : Gear v d n (Ev v n) Loc where
  addr c r f := .inr (.buffer d c r f)
  fill x f := .inr (.fill d x f)
  pull x f := .inr (.pull d x f)
  ready x := .inr (.point d x .ready)
  fire x := .inr (.point d x .fire)
  drain x := .inr (.point d x .drain)
  publish x := .inr (.point d x .publish)
  consume x := .inr (.point d x .consume)
  finish x := .inr (.point d x .finish)
  tag := Sum.elim (fun _ => none) Reference.tag
  job := (Reference.gear v d n).job

def sites (v : Pair.Trace B) (d : D) (n : Nat) : Sites (Ev v n) where
  load c s r q op i f := .inl (d,.get c s r q op i f)
  close _ _ i := .inl (d,.port i)
  report _ _ _ i := .inl (d,.port i)
  vote _ _ _ i := .inl (d,.port i)
  issue _ _ i := .inl (d,.port i)
  applyAt _ _ i := .inl (d,.port i)
  sample _ _ i := .inl (d,.port i)

theorem landing (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) (d : D) :
    LandingLayout (program (merged cold n a)) (mapping v d n) (sites v d n) := by
  have h := Reuse.Projection.layout cold n (a d)
  constructor
  · intro c s r q op i act t f yes
    obtain ⟨rd,wr,reg,_⟩ := h.typed c s r q op i act t f yes
    exact ⟨rd,(Reuse.Projection.enlarged cold n (a d)).writes (.put c s q f) wr,reg,rfl,rfl⟩
  intro c s q f z wr loc
  cases z with
  | inr => contradiction
  | inl pair =>
    obtain ⟨e,k⟩ := pair
    change Sum.inl (e,Reuse.Projection.address k) = Sum.inl (d,Cell.rdma c s (q%4) f) at loc
    obtain ⟨eq,addr⟩ := Prod.mk.inj (Sum.inl.inj loc)
    subst e
    obtain ⟨w,t,p,act,same,id⟩ := Reuse.Projection.allPacked (v := v) (n := n)
      (d := d) (q := q) (c := c) (s := s) (f := f) (w := k) wr addr
    exact .inr ⟨w,t,p,act,same,congrArg (fun z => (Sum.inl (d,z) : Ev v n)) id⟩

theorem raw (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) (d : D) :
    LandingWords (program (merged cold n a)) (mapping v d n) (a d) :=
  fun _ _ _ _ _ res f _ => Reuse.Projection.packetValue (a d) res f

variable {X : Execution (Ev v n) Nat}

theorem liftLeft {i j : Landing} (d : D)
    (h : Link (program (Reuse.Projection.schedule v n (a d)))
      (execution (Reuse.Projection.schedule v n (a d))) i j) :
    Link (program (merged cold n a)) X (.inl (d,i)) (.inl (d,j)) :=
  .localOrder (twice (h.cause (consistent (Reuse.Projection.valid cold n (a d)))))

theorem liftRight {i j : Reference.Event v n}
    (h : Link (program (Reference.schedule cold n a))
      (execution (Reference.schedule cold n a)) i j) :
    Link (program (merged cold n a)) X (.inr i) (.inr j) :=
  .localOrder (h.cause (Reference.consistentAt cold a n))

theorem credit (cold : v.state 0 = Pair.initial B) (n : Nat) (a : ∀ d, Bytes B d) (d : D) {X : Execution (Ev v n) Nat} :
    Handover (program (merged cold n a)) X (mapping v d n) (sites v d n) := by
  have h := Reuse.Projection.handover cold n (a d) (execution (Reuse.Projection.schedule v n (a d)))
  constructor
  · intro c s r q op i act t f yes
    exact liftLeft d (h.supply c s r q op i act t f yes)
  · intro c s r q g t u b e k l m op i w lo hi f yes
    obtain ⟨a1,a2⟩ := h.finish c s r q g t u b e k l m op i w lo hi f yes
    exact ⟨liftLeft d a1,liftLeft d a2⟩
  · intro c s r q amount g t u b e k i l m
    obtain ⟨a1,a2⟩ := h.vote c s r q amount g t u b e k i l m
    exact ⟨liftLeft d a1,liftLeft d a2⟩
  intro c s t p g l r w k yes lim
  obtain ⟨a1,a2,_⟩ := h.pay c s t p g l r w k yes lim
  refine ⟨liftLeft d a1,liftLeft d a2,?_⟩
  intro f _
  have bill := yes.bill.actual
  have pack : Reuse.Reserved v d n c s ((B.slice c).ticket d s t) t p :=
    ⟨lim,bill.packed,bill.ticket,rfl⟩
  apply Link.localOrder
  apply twice
  change lt (r,0) (Reuse.Projection.stamp v d n (.put c s ((B.slice c).ticket d s t) f))
  rw [Reuse.Projection.putTime pack]
  rcases Nat.eq_or_lt_of_le bill.clocks.2 with eq|lt
  · exact .inr ⟨eq,Nat.zero_lt_one⟩
  · exact .inl lt

#assert_proof_axioms trailing
#assert_proof_axioms valid
#assert_proof_axioms allReads
#assert_proof_axioms landing
#assert_proof_axioms credit
#print axioms valid
end EveningC.Whole
