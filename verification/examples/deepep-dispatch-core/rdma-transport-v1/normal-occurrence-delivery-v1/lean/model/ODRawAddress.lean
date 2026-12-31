import ODByteView

/-!
Classify an untagged observation by a live allocation table. Numeric
pointers may be reused in a different address space or call. The table
describes the current receiving tensors, including their allocated row
counts. It need not contain a single token, expert or source value.
-/
namespace Q1.OccurrenceDelivery.Physical
open ByteView (Address Tensor Load idxAt wtAt signed64)
set_option maxRecDepth 32768
set_option maxHeartbeats 2200000

abbrev Region := Dest × Tensor

structure Table where
  call : Nat
  space : Dest → Nat
  base : Region → Nat
  rows : Dest → Nat

structure Raw where
  call : Nat
  space : Nat
  ptr : Nat
  size : Nat
  word : Nat
  deriving DecidableEq, Repr

def stride : Tensor → Nat
  | .hidden => 1536
  | .header => 8
  | .idx => 32
  | .weight => 16

def stop (t : Table) (k : Region) := t.base k + stride k.2 * t.rows k.1

/-- Only distinct live regions in the same address space are compared. -/
def Separate (t : Table) : Prop :=
  ∀ a b : Region, a ≠ b → t.space a.1 = t.space b.1 →
    stop t a ≤ t.base b ∨ stop t b ≤ t.base a

def Hit (t : Table) (p : Raw) (k : Region) : Prop :=
  p.call = t.call ∧ p.space = t.space k.1 ∧ 0 < p.size ∧
    t.base k ≤ p.ptr ∧ p.ptr + p.size ≤ stop t k

instance (t : Table) (p : Raw) (k : Region) : Decidable (Hit t p k) := by
  unfold Hit
  infer_instance

def regions : List Region :=
  destinations.flatMap fun z =>
    [(z,.hidden),(z,.header),(z,.idx),(z,.weight)]

theorem covers (a : Region) : a ∈ regions := by
  obtain ⟨⟨d,r⟩,f⟩ := a
  have member : (d,r) ∈ destinations := by
    exact List.mem_flatMap.mpr ⟨d,List.mem_finRange _,List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨(d,r),member,?_⟩
  cases f <;> simp

/-- Reject ambiguity instead of assigning the first matching array. -/
def sole : List Region → Option Region
  | [] => none
  | x :: xs => if xs.all (fun y => decide (y = x)) then some x else none

theorem sole_iff (xs : List Region) (a : Region) :
    sole xs = some a ↔ a ∈ xs ∧ ∀ b ∈ xs, b = a := by
  cases xs with
  | nil => simp [sole]
  | cons x xs =>
    simp only [sole,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      split at h
      · rename_i eq
        cases Option.some.inj h
        exact ⟨List.mem_cons_self,fun b hb => (List.mem_cons.mp hb).elim id (eq b)⟩
      contradiction
    · rintro ⟨_,all⟩
      have eq := all x List.mem_cons_self
      subst a
      exact ite_eq_left (fun b hb => all b (List.mem_cons_of_mem _ hb))

def label (t : Table) (p : Raw) : Option Region :=
  sole (regions.filter fun k => decide (Hit t p k))

theorem label_iff (t : Table) (p : Raw) (a : Region) :
    label t p = some a ↔ Hit t p a ∧ ∀ b, Hit t p b → b = a := by
  simp only [label,sole_iff,List.mem_filter,covers,true_and,decide_eq_true_eq]

theorem hits_unique {t : Table} {p : Raw} (nonoverlap : Separate t)
    {a b : Region} (left : Hit t p a) (right : Hit t p b) : a = b := by
  obtain ⟨_,sp,pos,lo,hi⟩ := left
  obtain ⟨_,sp',_,lo',hi'⟩ := right
  by_cases bad : a = b
  · exact bad
  have := nonoverlap a b bad (sp.symm.trans sp')
  omega

def resolve (t : Table) (p : Raw) : Option Load :=
  (label t p).map fun k => ⟨⟨k.1,k.2,p.ptr - t.base k⟩,p.word⟩

theorem resolve_iff {t : Table} (sep : Separate t) (p : Raw)
    (z : Dest) (f : Tensor) (off word : Nat) :
    resolve t p = some ⟨⟨z,f,off⟩,word⟩ ↔
      Hit t p (z,f) ∧ p.ptr = t.base (z,f) + off ∧ p.word = word := by
  constructor
  · intro ok
    obtain ⟨⟨u,g⟩,tag,eq⟩ := Option.map_eq_some_iff.mp ok
    have hit := ((label_iff t p (u,g)).mp tag).1
    simp only [Load.mk.injEq,Address.mk.injEq] at eq
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := eq
    exact ⟨hit,(Nat.add_sub_of_le hit.2.2.2.1).symm,rfl⟩
  · rintro ⟨hit,addr,rfl⟩
    have tag := (label_iff t p (z,f)).mpr ⟨hit,fun _ h => hits_unique sep h hit⟩
    rw [resolve,tag]
    simp only [Option.map_some,addr,Nat.add_sub_cancel_left]

def pair (t : Table) (a b : Raw) : Option ByteView.Cell :=
  if a.size = 8 ∧ b.size = 4 then
    (resolve t a).bind fun x => (resolve t b).bind fun y => ByteView.decode x y
  else none

def AtIndex (t : Table) (a : Raw) (z : Dest) (j : Nat) (i : Pos) : Prop :=
  a.call = t.call ∧ a.space = t.space z ∧ a.size = 8 ∧ j < t.rows z ∧
    a.ptr = t.base (z,.idx) + (32*j + 8*i.val)

def AtWeight (t : Table) (b : Raw) (z : Dest) (j : Nat) (i : Pos) : Prop :=
  b.call = t.call ∧ b.space = t.space z ∧ b.size = 4 ∧ j < t.rows z ∧
    b.ptr = t.base (z,.weight) + (16*j + 4*i.val)

theorem index_iff {t : Table} (sep : Separate t) (p : Raw)
    (z : Dest) (j : Nat) (i : Pos) (w : Nat) :
    p.size = 8 ∧ resolve t p = some ⟨idxAt z j i,w⟩ ↔ AtIndex t p z j i ∧ p.word = w := by
  rw [idxAt,resolve_iff sep]
  simp only [Hit,stop,stride,AtIndex]
  constructor
  · rintro ⟨s,⟨c,d,_,_,hi⟩,pos,rfl⟩
    exact ⟨⟨c,d,s,by omega,pos⟩,rfl⟩
  · rintro ⟨⟨c,d,s,lt,pos⟩,rfl⟩
    exact ⟨s,⟨c,d,by omega,by omega,by omega⟩,pos,rfl⟩

theorem weight_iff {t : Table} (sep : Separate t) (p : Raw)
    (z : Dest) (j : Nat) (i : Pos) (w : Nat) :
    p.size = 4 ∧ resolve t p = some ⟨wtAt z j i,w⟩ ↔ AtWeight t p z j i ∧ p.word = w := by
  rw [wtAt,resolve_iff sep]
  simp only [Hit,stop,stride,AtWeight]
  constructor
  · rintro ⟨s,⟨c,d,_,_,hi⟩,pos,rfl⟩
    exact ⟨⟨c,d,s,by omega,pos⟩,rfl⟩
  · rintro ⟨⟨c,d,s,lt,pos⟩,rfl⟩
    exact ⟨s,⟨c,d,by omega,by omega,by omega⟩,pos,rfl⟩

/-- The two raw inputs contain no destination, tensor tag, row or lane. -/
theorem pair_iff {t : Table} (sep : Separate t) (a b : Raw) (z : Dest)
    (j : Nat) (i : Pos) (e : Int) (bits : Nat) :
    pair t a b = some (z,j,i,e,bits) ↔
      AtIndex t a z j i ∧ AtWeight t b z j i ∧
      a.word < 18446744073709551616 ∧ b.word < 4294967296 ∧
      signed64 a.word = e ∧ b.word = bits := by
  constructor
  · intro eq
    unfold pair at eq
    split at eq
    · rename_i widths
      obtain ⟨x,xa,tail⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨y,yb,result⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨ix,wt,hi,hw,se,sw⟩ := (ByteView.decode_iff ..).mp result
      have atA := (index_iff sep a z j i x.word).mp ⟨widths.1,xa.trans (by rw [← ix])⟩
      have atB := (weight_iff sep b z j i y.word).mp ⟨widths.2,yb.trans (by rw [← wt])⟩
      exact ⟨atA.1,atB.1,atA.2.symm ▸ hi,atB.2.symm ▸ hw,
        (congrArg signed64 atA.2).trans se,atB.2.trans sw⟩
    contradiction
  · rintro ⟨aa,bb,hi,hw,se,sw⟩
    obtain ⟨a8,va⟩ := (index_iff sep a z j i a.word).mpr ⟨aa,rfl⟩
    obtain ⟨b4,vb⟩ := (weight_iff sep b z j i b.word).mpr ⟨bb,rfl⟩
    rw [pair,ite_eq_left ⟨a8,b4⟩,va,vb]
    exact (ByteView.decode_iff ..).mpr ⟨rfl,rfl,hi,hw,se,sw⟩

end Q1.OccurrenceDelivery.Physical
