import ActiveInputs
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Four

def retained (slots : List Nat) (z : A) :=
  if z.1 = 15 then (slots[z.2/4]?).getD 0 else 0

def Integrated (rs : List Row) (slots : List Nat) :=
  let e := retained slots
  let p := prog (body rs) e
  let x := exec (body rs) e
  let d := view (body rs) e
  slots.length = 1584 ∧ aligned rs ∧ Consistent p x ∧ d.Complete ∧
  Observed (queue (body rs) e) rs ∧
  (∀ j c, p.writeValue (.prior (data j c)) = (slots[396*(j%4)+c.val]?).getD 0) ∧
  ∀ j (hj : j < rs.length),
    let z := rs[j]
    (∀ w : Fin 384, x.readsFrom (d.effect j bulkLD w.val) = .put j (Use.x w).col ∧
      x.readValue (d.effect j bulkLD w.val) = xword z w.val) ∧
    (∀ k : Fin 4,
      let field := src (producer z) z.q k
      let id := x.readValue (d.effect j (idLD k.val) 0)
      id = field.1%4294967296 ∧ ((BitVec.ofNat 32 id).signExtend 64).toNat = field.1 ∧
      x.readValue (d.effect j (wtLD k.val) 0) = field.2) ∧
    (∀ u, d.listed j u → ∀ t, j < t → j%4 = t%4 → t < rs.length →
      x.cause u (.ack (headAt t/2-1)) ∧ ∀ c, x.cause u (.put t c))

theorem instantiate {rs : List Row} {slots : List Nat} (h : aligned rs) (len : slots.length = 1584) :
    Integrated rs slots := by
  let e := retained slots
  let b := body rs
  refine ⟨len,h,ok b e,complete b e,observed b e h,?_,?_⟩
  · intro j c
    have outside := controls j c
    have ix : (data j c).2/4 = 396*(j%4)+c.val := by simp [data,offset];omega
    simp only [prog,outside.1,outside.2,or_self,ite_false,retained,ix]
    rfl
  · intro j hj
    refine ⟨fun w => ⟨(activeX h e j hj w).1.1,(activeX h e j hj w).2.1⟩,activeID h e j hj,?_⟩
    intro u hit t lt same ht
    have protect := (order b e).mapped (ok b e) h (observed b e h) j t lt same ht u hit
    exact ⟨protect.2.2.1,protect.2.2.2.1⟩

theorem captured : Integrated runA entryA ∧ Integrated runB entryB :=
  ⟨instantiate runAOk lengthA,instantiate runBOk lengthB⟩

#assert_proof_axioms captured
end Four
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
