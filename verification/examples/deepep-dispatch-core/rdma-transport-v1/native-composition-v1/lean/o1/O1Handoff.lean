import O1Cells
import O1Retention

/-! The payload reads are absent from the premises below. A caller
exhibits program order or matched release/acquire operations for the
control-to-causality obligations. A logical clock inequality alone gives
no such edge. No inference about CUDA scopes or proxies is made. -/
namespace Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal
open CommVerify.EventGraph
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {P : Program E A Nat} {X : Execution E Nat} {m : Map v d n E A}

inductive Link (P : Program E A Nat) (X : Execution E Nat) : E → E → Prop
  | localOrder {i j} : P.programOrder i j → Link P X i j
  | synchronize {i s r j} : P.programOrder i s → P.access r = .read →
      X.readsFrom r = s → P.release s → P.acquire r → P.scopeCompatible s r →
      P.programOrder r j → Link P X i j
  | trans {i j k} : Link P X i j → Link P X j k → Link P X i k

theorem Link.cause {i j : E} (h : Link P X i j) (ok : Consistent P X) : X.cause i j := by
  induction h with
  | localOrder edge => exact ok.programOrderCausal edge
  | synchronize lo read rf rel acq scope hi => exact ok.handoff read rf rel acq scope lo hi
  | trans _ _ a b => exact ok.causeTrans a b

/-- All quantified times are forced by the given row. Tile uses of two
rows in one batch can share a request; tile retirement needs its own
ordering evidence. No recycling edge is required for the dense output. -/
structure Edges (P : Program E A Nat) (X : Execution E Nat) (m : Map v d n E A) : Prop where
  supply : ∀ (x : Row v d n) i, Line v d x.r n x.item i →
    ∀ t, Link P X (m.writer x t) (m.read x t)
  rdma : ∀ (x y : Row v d n) i j, Line v d x.r n x.item i → Line v d y.r n y.item j →
    x.item.point.channel = y.item.point.channel → x.item.source = y.item.source →
    x.item.ticket%4 = y.item.ticket%4 → i.wait < j.pack →
    ∀ f, Link P X (m.read x (.rdma f)) (m.writer y (.rdma f))
  nvl : ∀ (x y : Row v d n) i j, Line v d x.r n x.item i → Line v d y.r n y.item j →
    x.item.point.channel = y.item.point.channel → x.r = y.r →
    x.item.point.index%4 = y.item.point.index%4 → i.finish < j.copy →
    ∀ u, Link P X (m.read x (.slot u)) (m.writer y (.slot u))
  tile : ∀ (x y : Row v d n) i j, Line v d x.r n x.item i → Line v d y.r n y.item j →
    x.item.point.channel = y.item.point.channel → x.r = y.r →
    x.item.point.index < y.item.point.index →
    ∀ w, Link P X (m.read x (.tile w)) (m.writer y (.tile w))

theorem Edges.ordered (h : Edges P X m) (cold : v.state 0 = Pair.initial B)
    (ok : Consistent P X) : Ordered X m := by
  constructor
  · intro x t
    obtain ⟨i,a⟩ := line cold x.actual
    exact (h.supply x i a t).cause ok
  intro x y t same lt
  obtain ⟨i,a⟩ := line cold x.actual
  obtain ⟨j,b⟩ := line cold y.actual
  cases t with
  | rdma f =>
    simp only [cell,Cell.rdma.injEq] at same
    obtain ⟨ch,s,slot,_⟩ := same
    exact (h.rdma x y i j a b ch s slot (a.rdmaReuse b ch s lt slot).1 f).cause ok
  | slot u =>
    simp only [cell,Cell.nvl.injEq] at same
    obtain ⟨ch,r,slot,_⟩ := same
    have g := b
    rw [← r] at g
    exact (h.nvl x y i j a b ch r slot (a.nvlReuse g ch lt slot).1 u).cause ok
  | tile w =>
    simp only [cell,Cell.tile.injEq] at same
    exact (h.tile x y i j a b same.1 same.2.1 lt w).cause ok
  | output f => exact (Nat.lt_irrefl 0 lt).elim

#assert_proof_axioms Link.cause
#assert_proof_axioms Edges.ordered
#print axioms Edges.ordered
end Q1.Progress.Output.Direct
