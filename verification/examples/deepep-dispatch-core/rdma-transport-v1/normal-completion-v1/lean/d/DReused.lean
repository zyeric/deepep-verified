import DExercise
import DPrivate
import DGrant

/-! Exercise two different reuse chains. The old RDMA user is q=0
in the final item's source. The old peer-slot user is j=5, without
specifying its source. They need not be the same user. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal
open Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
variable {n : Nat} (cut : Cut v n) (c d : D)

include cut in
theorem firstTicket (s : S) :
    ∃ x : Direct.Row v d n, x.r = 7 ∧ x.item.point.channel = c ∧
      x.item.source = s ∧ x.item.ticket = 0 := by
  have hit : wants B d 7 s (c.val*5) ∧
      Inverse.locate B d 7 s (c.val*5) = some ⟨c,0,0,0⟩ := by
    unfold wants
    rcases two c with rfl|rfl <;> rcases two d with rfl|rfl <;>
      rcases two s with rfl|rfl <;> decide +kernel
  obtain ⟨e,h,k,_⟩ := ((cut.rows d 7).delivery s (c.val*5)).mp hit.1
  have ids := Inverse.actual h
  rw [k] at ids
  have eq := Option.some.inj (ids.symm.trans hit.2)
  exact ⟨⟨7,e,h⟩,rfl,congrArg Inverse.Indices.channel eq,congrArg Prod.fst k,
    congrArg Inverse.Indices.rdma eq⟩

include cut in
theorem oldPeer : ∃ x : Direct.Row v d n, x.r = 7 ∧
    x.item.point.channel = c ∧ x.item.point.index = 5 := by
  have inside : Consumed v d 7 n ⟨c,5⟩ := by
    change 5 < taken (v.channel c) d 7 n
    rw [ten cut]
    decide
  obtain ⟨e,h,pos⟩ := Output.origin cut.cold inside
  exact ⟨⟨7,e,h⟩,rfl,congrArg Point.channel pos,congrArg Point.index pos⟩

variable (a : Source v n input)
def Reused (y : Direct.Row v d n) (w : Clocks) :=
  let m := a.m d
  let b := a.w d
  let seen := EveningC.Returned a.g.p a.g.x
  (∃ stamp, Funding.Grant v d n y.item w stamp ∧
    ∀ t, Funding.Grant v d n y.item w t → t = stamp) ∧
  (∃ x : Direct.Row v d n, ∃ i : Clocks,
    Line v d x.r n x.item i ∧ x.r = 7 ∧ x.item.point.channel = c ∧
    x.item.source = y.item.source ∧ x.item.ticket = 0 ∧ i.wait < w.pack ∧
    ∀ u : Use, seen (m.writer x (.rdma u.field)) (m.read x (.rdma u.field))
      (m.writer y (.rdma u.field))) ∧
  (∃ x : Direct.Row v d n, ∃ i : Clocks,
    Line v d x.r n x.item i ∧ x.r = 7 ∧ x.item.point.channel = c ∧
    x.item.point.index = 5 ∧ i.wait < w.copy ∧ i.finish < w.copy ∧
    (∀ u : Use, seen (b.fill x u.field) (b.pull x u.field) (b.fill y u.field) ∧
      seen (m.writer x (.slot u)) (m.read x (.slot u)) (m.writer y (.slot u))) ∧
    ∀ z, seen (m.writer x (.tile z)) (m.read x (.tile z)) (m.writer y (.tile z)))

include cut in
theorem reused (ready : Q1.Progress.Evening.Provider v n)
    {s e w} (col : Column n c d s e w) (nine : e.point.index = 9) :
    Reused c d a ⟨7,e,col.actual⟩ w := by
  let y : Direct.Row v d n := ⟨7,e,col.actual⟩
  have hit : EveningC.At y w := col.line
  have q : y.item.ticket = 4 := col.ticket
  have j : y.item.point.index = 9 := nine
  refine ⟨Funding.grant cut ready col.line (Nat.le_of_eq col.ticket.symm),?_,?_⟩
  · obtain ⟨x,r,k,src,ticket⟩ := firstTicket cut c d y.item.source
    obtain ⟨i,l⟩ := Output.line cut.cold x.actual
    have earlier := (a.provider d).rdmaReturn (x := x) (y := y) l hit
      (k.trans col.channel.symm) src (by omega) (by omega)
    exact ⟨x,i,l,r,k,src,ticket,(earlier (.x 7)).1,fun u => (earlier u).2.2⟩
  · obtain ⟨x,r,k,pos⟩ := oldPeer cut c d
    obtain ⟨i,l⟩ := Output.line cut.cold x.actual
    have owner : EveningC.Owner x y := ⟨k.trans col.channel.symm,r⟩
    have lt : x.item.point.index < y.item.point.index := by omega
    have data := a.provider d
    have prev := data.privateReturn l hit owner lt
    have peer := data.peerReturn l hit owner lt (by omega)
    exact ⟨x,i,l,r,k,pos,(prev (.x 7)).1,(peer (.x 7)).1,
      fun u => ⟨(prev u).2.2,(peer u).2.2⟩,data.tileReturn owner lt⟩

#assert_proof_axioms firstTicket
#assert_proof_axioms oldPeer
#assert_proof_axioms reused
#print axioms reused
end Q1.Progress.Output.Dispatch.Wrap
