import ActiveWitness
import PayloadBytes
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Four

def producer (z : Row) : Fin 2 := ⟨z.domain%2,by omega⟩

def xword (z : Row) (b : Nat) :=
  if b = 0 then z.tag else 0x40000000 + 1048576*z.domain + 512*z.q + b

def body (rs : List Row) (j : Nat) (c : Col) :=
  if h : j < rs.length then
    let z := rs[j]
    let col := src (producer z) z.q ⟨(c.val-386)%4,by omega⟩
    if c.val < 384 then xword z c.val
    else if c.val = 384 then z.domain else if c.val = 385 then 128
    else if c.val < 390 then col.1%4294967296
    else if c.val < 394 then col.2 else 0
  else 0

theorem activeX {rs : List Row} (h : aligned rs) (e : A → Nat)
    (j : Nat) (hj : j < rs.length) (w : Fin 384) :
    let z := rs[j]
    let u := (view (body rs) e).effect j bulkLD w.val
    let p := prog (body rs) e
    let x := exec (body rs) e
    Exact p x u (.put j (Use.x w).col) ∧ x.readValue u = xword z w.val ∧
    (4 ≤ j → x.readsFrom u ≠ .put (j-4) (Use.x w).col) ∧ x.readsFrom u ≠ .prior (data j (Use.x w).col) := by
  have read := (order (body rs) e).current (ok _ _) j (by rwa [← h.1]) (.x w)
  refine ⟨read,read.2.trans ?_,?_,?_⟩
  · change body rs j (Use.x w).col = _
    simp [body,hj,Use.col,w.isLt]
  · intro wrap
    change (exec (body rs) e).readsFrom ((view (body rs) e).load j (.x w)) ≠ _
    rw [read.1]
    change E.put j _ ≠ _
    intro eq; have := (E.put.inj eq).1; omega
  · change (exec (body rs) e).readsFrom ((view (body rs) e).load j (.x w)) ≠ _
    rw [read.1]
    change E.put j _ ≠ _
    simp

theorem activeID {rs : List Row} (h : aligned rs) (e : A → Nat)
    (j : Nat) (hj : j < rs.length) (k : Fin 4) :
    let z := rs[j]
    let inPair := src (producer z) z.q k
    let x := exec (body rs) e
    let d := view (body rs) e
    let id := x.readValue (d.effect j (idLD k.val) 0)
    let weight := x.readValue (d.effect j (wtLD k.val) 0)
    id = inPair.1%4294967296 ∧
    ((BitVec.ofNat 32 id).signExtend 64).toNat = inPair.1 ∧ weight = inPair.2 := by
  have hi : j < 128 := by rwa [← h.1]
  have valid := (position h j hj).2.2.1
  let z := rs[j]
  have id : (exec (body rs) e).readValue ((view (body rs) e).load j (.idx k)) =
      (src (producer z) z.q k).1%4294967296 := by
    refine ((order (body rs) e).current (ok (body rs) e) j hi (.idx k)).2.trans ?_
    change body rs j (Use.idx k).col = _
    simp [body,Use.col,hj,Nat.mod_eq_of_lt k.isLt,z,show 386+k.val < 390 by omega] <;> repeat' first | rfl | omega | split
  refine ⟨id,?_,((order (body rs) e).current (ok (body rs) e) j hi (.wt k)).2.trans ?_⟩
  · exact (Payload.fromWire _ (id.symm ▸ Nat.mod_lt _ (by decide))).trans
      ((congrArg Pack.widen id).trans (Pack.cast _ (Payload.signed _ ⟨_,valid⟩ k)))
  · change body rs j (Use.wt k).col = _
    have ix : (390+k.val-386)%4 = k.val := by omega
    simp [body,Use.col,hj,ix,show 390+k.val < 394 by omega] <;> repeat' first | rfl | omega | split

#assert_proof_axioms activeX
#assert_proof_axioms activeID
end Four
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
