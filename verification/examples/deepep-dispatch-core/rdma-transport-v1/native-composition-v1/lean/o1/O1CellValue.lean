import O1Commit

/-! A strengthened logical projection on the *given* consumed rows.
These helper facts allow a single incoming word to serve all its readers.
Equal data bits play no part in establishing identity. -/
namespace Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {x y : Row v d n}

theorem samePacket (c : x.item.point.channel = y.item.point.channel)
    (s : x.item.source = y.item.source) (q : x.item.ticket = y.item.ticket) :
    x.item.token = y.item.token ∧ x.item.key B = y.item.key B := by
  have member := x.actual.member
  have which := x.actual.locate
  rw [c,s] at member which
  have eq := ticketUnique member y.actual.member (which.trans (q.trans y.actual.locate.symm))
  exact ⟨eq,by rw [Item.key,Item.key,c,s,eq]⟩

theorem sameEntry (c : x.item.point.channel = y.item.point.channel)
    (r : x.r = y.r) (j : x.item.point.index = y.item.point.index) : x = y := by
  rcases x with ⟨u,e,a⟩
  rcases y with ⟨w,g,b⟩
  dsimp only at r c j
  subst w
  have same := a.byPoint b (by
    have ext {p q : Point} (h : p.channel = q.channel) (z : p.index = q.index) : p = q := by
      cases p; cases q; exact congr (congrArg Point.mk h) z
    exact ext c j)
  subst g
  rfl

namespace Ideal

def payload (a : Bytes B d) (x : Row v d n) : Stage → Nat
  | .rdma f => a.wire x f
  | .slot u => a.wire x u.field
  | .tile w => a.wire x (.x w)
  | .output f => Q.compute (a.input x.r)
      (fun u => a.wire x u.field) (fun w => a.wire x (.x w)) f

theorem unique (a : Bytes B d) {t u : Stage}
    (same : cell x t = cell y u) (which : ticket x t = ticket y u) :
    payload a x t = payload a y u := by
  cases t <;> cases u <;> simp only [cell,Cell.rdma.injEq,Cell.nvl.injEq,Cell.tile.injEq,
    Cell.output.injEq,reduceCtorEq] at same <;> try contradiction
  · obtain ⟨c,s,_,rfl⟩ := same
    have k := (samePacket (x := x) (y := y) c s which).2
    simp only [payload,Bytes.wire,k]
  · obtain ⟨c,r,_,f⟩ := same
    have eq := sameEntry (x := x) (y := y) c r which
    rw [payload,payload,eq,f]
  · obtain ⟨c,r,rfl⟩ := same
    rw [sameEntry (x := x) (y := y) c r which]
  · obtain ⟨r,k,rfl⟩ := same
    rename_i f
    have eq := rowUnique (x := x) (y := y) f
      (by simp only [cell,Cell.output.injEq];exact ⟨r,k,trivial⟩)
    rw [eq]

#assert_proof_axioms samePacket
#assert_proof_axioms unique
end Ideal
end Q1.Progress.Output.Direct
