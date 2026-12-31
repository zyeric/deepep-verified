import SparseConsistent
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h

theorem token (j : Nat) (hj : j < 26) :
    (p.s.row j).token/128 = (p.src j).val ∧ (p.s.row j).token%128 = 64+p.q j ∧
    (p.s.row j).sent = 0x3f001080+1024*(p.src j).val+(64+p.q j) := by
  obtain ⟨hi,_,eq,_⟩ := h.line j hj
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sent,_⟩ := h.shape.hit j (h.sizeAt hj)
  omega

theorem fields (j : Nat) (hj : j < 26) (k : Fin 4) :
    p.s.arg j k = p.arg j k ∧ p.result (p.dst j) k = expected (p.arg j k) :=
  (h.line j hj).2.2.2.2.2.2.2.2.2.2.2.2 k

theorem carry (j : Nat) (hj : j < 26) (c : Col) :
    p.s.payload j c = p.valueAt (p.src j) (p.q j) c := by
  obtain ⟨hi,lo,tag⟩ := h.token j hj
  have mask := (h.line j hj).2.2.2.1
  have a (k : Fin 4) := (h.fields j hj k).1
  simp only [Shape.payload,valueAt,a,arg,hi,lo,tag,mask]

theorem restore (a : Fin 2) (i : Nat) (hi : i < 64) (k : Fin 4) :
    let c := (Use.idx k).col
    p.raw a i c = (p.inputs a i k).1 ∧
    Pack.widen (p.valueAt a i c) = p.raw a i c := by
  have legal := (h.routes a ⟨i,hi⟩).2.1 k
  change Pack.admissible (p.inputs a i k).1 at legal
  have r : p.raw a i (Use.idx k).col = (p.inputs a i k).1 := by
    simp [raw,Use.col,show 386+k.val < 390 by omega]
  refine ⟨r,?_⟩
  rw [r]
  simp [valueAt,Use.col,Nat.mod_eq_of_lt k.isLt,show 386+k.val < 390 by omega,
        show ¬386+k.val < 384 by omega,show 386+k.val ≠ 384 by omega,
        show 386+k.val ≠ 385 by omega,Pack.cast _ legal]

theorem fired (j : Nat) (hj : j < 26) (v : Use) :
    100*p.s.rx j v < p.beginAt true j+700 := by
  rw [h.rx j hj];cases v <;> simp [Four.lag]

theorem waited {f : Nat → Nat} (j : Nat) (hj : j < 26) :
    p.beginAt false j+650 < 100*p.s.stamp f (.post (p.s.own j)) ∧
    p.beginAt true j+700 < 100*p.s.stamp f (.pay (p.s.seen j)) := by
  have a := h.shape.place _ (h.sizeAt hj)
  have := h.shape.bounds _ a.1
  simp only [Shape.stamp]
  simp [beginAt];omega

#assert_proof_axioms carry
#assert_proof_axioms restore
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
