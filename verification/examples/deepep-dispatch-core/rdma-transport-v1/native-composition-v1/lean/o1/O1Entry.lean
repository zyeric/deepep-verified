import O1Layout
import O1Path

/-! A coordinate in a consumed queue and its minimal source annotation.
All remaining clocks, both generations and the row are recoverable.
The different readers and destinations have different output allocations. -/
namespace Q1.Progress.Output

structure Point where
  channel : D
  index : Nat
  deriving DecidableEq, Repr

structure Item where
  point : Point
  source : S
  ticket : Nat
  token : Nat
  clock : Nat
  deriving DecidableEq, Repr

variable {B : Launch} (v : Pair.Trace B) (d : D) (r : R) (n : Nat)

def Consumed (p : Point) := p.index < taken (v.channel p.channel) d r n

def Item.key (B : Launch) (e : Item) : Key :=
  (e.source,(B.slice e.point.channel).first e.source+e.token)

def Item.row (B : Launch) (d : D) (r : R) (e : Item) :=
  Output.row B d r e.source e.point.channel e.ticket

structure Actual (e : Item) : Prop where
  member : e.token ∈ (B.slice e.point.channel).tokens d e.source
  locate : (B.slice e.point.channel).ticket d e.source e.token = e.ticket
  action : Copy (v.channel e.point.channel) d r e.source e.ticket e.point.index e.clock
  consumed : Consumed v d r n e.point


variable {v d r n} {e f : Item} {p : Point}

theorem origin (cold : v.state 0 = Pair.initial B) (h : Consumed v d r n p) :
    ∃ e, Actual v d r n e ∧ e.point = p := by
  obtain ⟨s,q,b,i,k,pub,l,z,_,route⟩ := path (u := v.channel p.channel)
    (d := d) (r := r) (n := n) (j := p.index) (congrFun cold _) h
  obtain ⟨x,m,t⟩ := (B.slice p.channel).atTicket route.copy.range
  exact ⟨⟨p,s,q,x,i⟩,⟨m,t,route.copy,h⟩,rfl⟩

namespace Actual
variable (h : Actual v d r n e)
include h

theorem source :
    (keys B d r)[e.row B d r]? = some (e.key B) :=
  lookup h.member h.locate h.action.hit

theorem eligible : wants B d r (e.key B).1 (e.key B).2 :=
  (mem B d r _ _).mp (List.mem_of_getElem? h.source)

theorem address : e.row B d r < (keys B d r).length :=
  (List.getElem?_eq_some_iff.mp h.source).choose

theorem reverseRow :
    NormalCombine.reverseRow (masks (B.slice e.point.channel) d e.source) r.val
      (base B d r e.source e.point.channel) e.token = some (e.row B d r) := by
  have m := h.member
  have on := (B.slice e.point.channel).routed r m
  rw [h.locate,h.action.hit] at on
  rw [reverse (((B.slice e.point.channel).mem _ _ _).mp m).1,← on,
    Item.row,row,rank m h.locate r]
  rfl

theorem lifetime (cold : v.state 0 = Pair.initial B) :
    ∃ b k p l f, f < n ∧
      Path (v.channel e.point.channel) d r e.source e.ticket e.point.index b e.clock k p l f := by
  obtain ⟨s,q,b,i,k,p,l,f,fn,route⟩ := path (u := v.channel e.point.channel)
    (d := d) (r := r) (n := n) (j := e.point.index) (congrFun cold _) h.consumed
  obtain ⟨rfl,rfl,rfl⟩ := h.action.sameOutput route.copy
  exact ⟨b,k,p,l,f,fn,route⟩
end Actual


theorem ticketUnique {a : Input} {s : S} {x y : Nat} (mx : x ∈ a.tokens d s)
    (my : y ∈ a.tokens d s) (eq : a.ticket d s x = a.ticket d s y) : x = y := by
  have h : (a.tokens d s)[a.ticket d s x]? = some x := by
    rw [List.getElem?_eq_getElem (a.ticket_lt mx),a.lookup mx]
  rw [eq,List.getElem?_eq_getElem (a.ticket_lt my),a.lookup my] at h
  exact (Option.some.inj h).symm

namespace Actual
variable {m : Nat} (h : Actual v d r n e) (z : Actual v d r m f)
include h z

theorem byPoint (eq : e.point = f.point) : e = f := by
  rcases e with ⟨⟨c,j⟩,s,q,x,i⟩
  rcases f with ⟨⟨c',j'⟩,s',q',y,i'⟩
  simp only [Point.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨ii,ss,qq⟩ := h.action.sameOutput z.action
  dsimp only at ii ss qq
  subst i' s' q'
  have eq := ticketUnique h.member z.member (h.locate.trans z.locate.symm)
  dsimp only at eq
  subst y
  rfl

theorem byKey (eq : e.key B = f.key B) : e = f := by
  rcases e with ⟨⟨c,j⟩,s,q,x,i⟩
  rcases f with ⟨⟨c',j'⟩,s',q',y,i'⟩
  simp only [Item.key,Prod.mk.injEq] at eq
  obtain ⟨rfl,eq⟩ := eq
  have left := side h.member
  have right := side z.member
  dsimp only at left right
  rw [eq,right] at left
  have cc : c = c' := by
    rcases two c with a|a <;> rcases two c' with b|b <;> simp_all
  subst c'
  have xy := Nat.add_left_cancel eq
  subst y
  have qq : q = q' := h.locate.symm.trans z.locate
  subst q'
  obtain ⟨ii,jj⟩ := h.action.sameInput z.action
  dsimp only at ii jj
  subst i' j'
  rfl

theorem byRow (eq : e.row B d r = f.row B d r) : e = f := by
  have left := h.source
  rw [eq,z.source] at left
  exact h.byKey z (Option.some.inj left).symm

theorem ordered (lt : before (e.key B) (f.key B)) : e.row B d r < f.row B d r := by
  have same : e.key B ≠ f.key B := by
    intro eq
    rw [eq] at lt
    rcases lt with l|⟨_,l⟩ <;> exact Nat.lt_irrefl _ l
  rcases Nat.lt_trichotomy (e.row B d r) (f.row B d r) with le|eq|gt
  · exact le
  · exact (same (congrArg (Item.key B) (h.byRow z eq))).elim
  · obtain ⟨i,hi⟩ := List.getElem?_eq_some_iff.mp z.source
    obtain ⟨j,hj⟩ := List.getElem?_eq_some_iff.mp h.source
    have rev := (sorted B d r).rel_getElem_of_lt i j gt
    rw [hi,hj] at rev
    unfold before at lt rev
    rcases lt with lt|⟨hs,lt⟩ <;> rcases rev with rev|⟨hx,rev⟩
    · exact (Nat.lt_asymm lt rev).elim
    · rw [hx] at lt
      exact (Nat.lt_irrefl _ lt).elim
    · rw [hs] at rev
      exact (Nat.lt_irrefl _ rev).elim
    · exact (Nat.lt_asymm lt rev).elim

end Actual
#assert_proof_axioms origin
#assert_proof_axioms Actual.reverseRow
#assert_proof_axioms Actual.byPoint
#assert_proof_axioms Actual.byRow
#assert_proof_axioms Actual.ordered

end Q1.Progress.Output
