import SparseWire
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h

variable (old : Body) (f : Nat → Nat)

theorem report (a : Fin 2) (r : Peer) {i} (hi : i < 64) :
    let v := p.t.visit a r (i/2)
    (p.program old).access (p.returned a r i) = .write ∧
    p.time f (p.returned a r i) = v.report := by
  obtain ⟨_,_,lt,_,_,_,_,_,bound,done,eq,_⟩ := h.cut a r (k:=i/2) (by omega)
  exact ⟨p.write (b:=.report a r) (i:=(p.t.visit a r (i/2)).doneAt) ⟨by omega,done⟩,eq⟩

theorem issuance (a : Fin 2) (r : Peer) (i : Nat) (hi : i < 64) :
    p.Issuance (p.program old) (p.run old f) a r i := by
  let v := p.t.visit a r (i/2)
  have head := h.before a r hi
  have view := exactAt (p:=p) (f:=f) old (.visible a r (i/2) (by omega))
  have b := h.cut a r (k:=i/2) (by omega)
  have cap : i/2 ≤ v.offer := b.1
  obtain ⟨posted,atTime⟩ := h.report old f a r hi
  have pos : p.time f (.aux (p.t.scanAt a r (i/2))) = v.scan := by
    dsimp only [Fused.Plan.scanAt];split <;> rfl
  obtain ⟨_,left,right,_,ret,read⟩ := h.scanFacts a r (i/2) (by omega)
  refine ⟨view.1,view.2,rfl,show i < 2*v.offer+2 by omega,posted,?_,?_,?_,?_,?_⟩
  · dsimp only [Fused.Plan.scanAt]
    split
    · exact p.typed (.retired a r _ (by omega) (by assumption))
    · exact p.typed (.report a r _ (by omega) (by assumption))
  · dsimp only [Fused.Plan.scanAt]
    split
    · rename_i zero
      refine ⟨⟨rfl,rfl⟩,?_⟩
      change p.time f (p.returned a r i) < (p.t.visit 0 r 0).last
      rw [atTime,←h.lastEq a r (i/2) (by omega)]
      exact b.2.2.2.2.2.2.2.2.2.2.2.1
    · rename_i nz
      have := (read nz).1
      refine ⟨⟨rfl,rfl⟩,?_,?_⟩
      · change 2*((p.t.visit a r (i/2)).sampled-1)+2 = _;omega
      · change i < 2*((p.t.visit a r (i/2)).sampled-1)+2;omega
  · change p.time f (p.returned a r i) < p.time f (.aux (p.t.scanAt a r (i/2)))
    rw [atTime,pos];exact left
  · change p.time f (.aux (p.t.scanAt a r (i/2))) < p.t.head a (i/2)
    rw [pos];exact right
  · intro m
    have metaRead := exactAt (p:=p) (f:=f) old (.inspect a r i m hi)
    refine ⟨metaRead.1,metaRead.2,?_,Nat.lt_of_le_of_lt head.2.1 head.2.2.1,
      Nat.lt_trans head.2.2.2.1 (h.inspect a r hi).1,?_⟩
    · change p.valueAt a i (Use.header 0 m).col = _
      rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> rfl
    · change p.inspectAt a r i < p.time f (p.returned a r i)
      rw [atTime];exact (h.inspect a r hi).2

theorem fetched (j : Nat) (hj : j < 26) (c : Col) :
    let X := p.run old f
    let a := p.src j
    let i := p.q j
    let u := p.fetch j c
    Exact (p.program old) X u (.aux (.write (.wire a c) i)) ∧
    X.cause (p.flag a 0 i 1) u ∧ X.cause u (p.returned a 0 i) ∧
    X.cause (p.step false j 650) (p.returned a 0 i) ∧
    X.cause (p.returned a 0 i) (.nvl (.post (p.s.own j))) := by
  obtain ⟨hi,b,_,done⟩ := h.hitAt j hj
  have tm := (h.report old f (p.src j) 0 hi).2
  refine ⟨⟨rfl,rfl⟩,b,?_,?_,?_⟩
  · change p.beginAt false j+100 < p.time f (p.returned (p.src j) 0 (p.q j))
    rw [tm];omega
  · change p.beginAt false j+650 < p.time f (p.returned (p.src j) 0 (p.q j))
    rw [tm];exact done
  · obtain ⟨_,_,_,_,_,_,_,_,_,work,stop,_⟩ := h.line j hj
    have := h.shape.bounds _ (h.shape.place _ (h.sizeAt hj)).1
    change p.time f (p.returned (p.src j) 0 (p.q j)) < 100*(100*p.s.post (p.s.own j))
    rw [tm];omega

#assert_proof_axioms issuance
#assert_proof_axioms fetched
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
