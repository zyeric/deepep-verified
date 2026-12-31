import SparseVisits
set_option maxRecDepth 32768
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map
variable (p : Map)

def down (X : Execution Event Nat) : Execution Op Nat where
  readsFrom u := match X.readsFrom (.nvl u) with
    | .nvl w => w
    | .aux _ => u
  readValue u := X.readValue (.nvl u)
  cause a b := X.cause (.nvl a) (.nvl b)
  coherence a b := X.coherence (.nvl a) (.nvl b)

variable {p} {X : Execution Event Nat} {old : Body}

theorem lifted (ok : Consistent (p.program old) X) {u} (rd : p.s.access u = .read) :
    X.readsFrom (.nvl u) = .nvl ((down X).readsFrom u) := by
  have addr := ok.rfSameAddress (r:=.nvl u) rd
  simp only [down]
  cases e : X.readsFrom (.nvl u)
  · rfl
  · rw [e] at addr;cases addr

theorem projected (ok : Consistent (p.program old) X) :
    Consistent (p.s.program p.s.payload old) (down X) where
  rfIsWrite := by
    intro u rd;have := ok.rfIsWrite (r:=.nvl u) rd
    rw [lifted ok rd] at this;exact this
  rfSameAddress := by
    intro u rd;have := ok.rfSameAddress (r:=.nvl u) rd
    rw [lifted ok rd] at this;exact Sum.inl.inj this
  valueAgreement := by
    intro u rd;have := ok.valueAgreement (r:=.nvl u) rd
    rw [lifted ok rd] at this;exact this
  programOrderCausal po := ok.programOrderCausal (.control po)
  directSyncCausal := by
    intro u rd rel acq _
    have rf := lifted ok rd
    change X.cause (.nvl ((down X).readsFrom u)) (.nvl u)
    rw [←rf]
    exact ok.directSyncCausal rd (by rw [rf];exact rel) acq trivial
  causeTrans a b := ok.causeTrans a b
  causeIrrefl a := ok.causeIrrefl (.nvl a)
  coherenceTyped c :=
    let b := ok.coherenceTyped c
    ⟨b.1,b.2.1,Sum.inl.inj b.2.2⟩
  coherenceTrans a b := ok.coherenceTrans a b
  coherenceIrrefl a := ok.coherenceIrrefl (.nvl a)
  coherenceTotal := by
    intro a b x y eq ne
    exact ok.coherenceTotal (a:=.nvl a) (b:=.nvl b) x y (congrArg Sum.inl eq)
      (fun e => ne (Event.nvl.inj e))
  causalWritesCoherent := by
    intro a b x y eq cause
    exact ok.causalWritesCoherent (a:=.nvl a) (b:=.nvl b) x y (congrArg Sum.inl eq) cause
  initializationCoherent := by
    intro a b x y eq init non
    exact ok.initializationCoherent (a:=.nvl a) (b:=.nvl b) x y (congrArg Sum.inl eq)
      (by cases a <;> exact init) (by cases b <;> exact non)
  noCommunicationCycle := by
    intro a b ab comm
    apply ok.noCommunicationCycle (a:=.nvl a) (b:=.nvl b) ab
    cases comm with
    | readsFrom rd =>
      have c : Communication (p.program old) X (X.readsFrom (.nvl a)) (.nvl a) := .readsFrom rd
      rwa [lifted ok rd] at c
    | fromRead rd co => exact .fromRead rd (by rw [lifted ok rd];exact co)

end Map
open Fused (Ev Bank)
open Fused.Plan (Part)
namespace Map.Valid
variable {p : Map} (h : p.Valid)
include h
variable {f : Nat → Nat} (sel : p.s.Picks f)
include sel


theorem ringRun (old : Body) : p.s.FitsRun p.s.payload old (down (p.run old f)) := by
  have e := h.shape.realize p.s.payload old sel
  refine ⟨projected (h.consistent sel old),⟨e.2.1.1,e.2.1.2⟩,?_⟩
  constructor
  · intro j hj c
    have lt := e.2.2.publish j hj c
    exact Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 100)
  · intro j hj v
    have lt := Nat.mul_lt_mul_of_pos_left (e.2.2.ready j hj v) (by decide : 0 < 100)
    cases v <;> try exact lt
    change 100*(100*p.s.watch f (p.s.seen j)) < 10000*p.s.watch f (p.s.seen j)+50
    omega
  · intro j hj v
    have rd : p.s.access (.load j v) = .read := by simp [Shape.access,hj]
    exact Nat.lt_of_le_of_lt (h.earlier sel rd)
      (Nat.mul_lt_mul_of_pos_left (e.2.2.depart j hj v) (by decide : 0 < 100))
  · intro j lo hj c
    exact Nat.mul_lt_mul_of_pos_left (e.2.2.reserve j lo hj c) (by decide : 0 < 100)

#assert_proof_axioms projected
#assert_proof_axioms ringRun
end Map.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse
