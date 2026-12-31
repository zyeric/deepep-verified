import ActiveRead
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

variable {U B : Type} {P : Program U B Nat} {X : Execution U Nat}
  {a : Arena P} {Q : Queue 128 P X} {d : Decode a}

-- Keep the publication and the observed consumer batch distinct.
-- In particular, there is no requirement that an ack exist for head 2.
structure Order (Q : Queue 128 P X) (d : Decode a) where
  drain : Nat → U
  exportAt : ∀ j, j < 128 → ∀ c, X.cause (a.write (put j c)) (drain j)
  postAt : ∀ j, j < 128 → P.programOrder (drain j) (Q.signal (Q.batch j))
  view : ∀ j, j < 128 → ∀ v, X.cause (Q.observe j) (d.load j v)
  wait : Nat → Fin 32 → U
  ready : ∀ j, j < 128 → ∀ v, X.cause (d.load j v) (wait j v.lane)
  joinAt : Nat → U
  sync : ∀ j, j < 128 → ∀ l, X.cause (wait j l) (joinAt j)
  pay : ∀ j h, j < h → Q.paid h → h ≤ 128 → P.programOrder (joinAt j) (Q.ack h)
  issueAt : Nat → U
  reserve : ∀ i, 4 ≤ i → i < 128 → P.programOrder (Q.poll i) (issueAt i)
  arrive : ∀ i, 4 ≤ i → i < 128 → ∀ c, X.cause (issueAt i) (a.write (put i c))

def Observed (Q : Queue 128 P X) (rows : List Row) :=
  ∀ j (h : j < rows.length), X.readValue (Q.observe j) = rows[j].tailValue ∧
    (4 ≤ j → X.readValue (Q.poll j) = rows[j].grant)

namespace Order
variable (b : Order Q d) (ok : Consistent P X)
include b ok

theorem delivered (j : Nat) (h : j < 128) (c : Col) :
    X.cause (a.write (put j c)) (Q.observe j) :=
  ok.causeTrans (b.exportAt j h c)
    (ok.causeTrans (ok.programOrderCausal (b.postAt j h)) (Q.acquired ok j h))

theorem reuse (j i : Nat) (lt : j < i) (eq : j%4 = i%4) (hi : i < 128) :
    ∃ h, j < h ∧ h ≤ i ∧ X.readsFrom (Q.poll i) = Q.ack h ∧ X.readValue (Q.poll i) = h ∧
      P.release (Q.ack h) ∧ (∀ c, X.cause (Q.ack h) (a.write (put i c))) ∧
      ∀ u, d.listed j u → X.cause u (Q.ack h) := by
  obtain ⟨h,paid,le,room,rf,value,rel,edge⟩ := Q.funded ok i (by omega) hi
  refine ⟨h,by omega,le,rf,value,rel,fun c => ok.causeTrans edge
    (ok.causeTrans (ok.programOrderCausal (b.reserve i (by omega) hi)) (b.arrive i (by omega) hi c)),?_⟩
  intro u use
  obtain ⟨v,rfl⟩ := (d.iffLoad j u).mp use
  exact ok.causeTrans (b.ready j (by omega) v) (ok.causeTrans (b.sync j (by omega) _)
    (ok.programOrderCausal (b.pay j h (by omega) paid (by omega))))

theorem protectedRead (j i : Nat) (lt : j < i) (eq : j%4 = i%4) (hi : i < 128)
    (v : Use) (c : Col) : X.cause (d.load j v) (a.write (put i c)) := by
  obtain ⟨_,_,_,_,_,_,fund,all⟩ := b.reuse ok j i lt eq hi
  exact ok.causeTrans (all _ ((d.iffLoad j _).mpr ⟨v,rfl⟩)) (fund c)

theorem current (j : Nat) (hj : j < 128) (v : Use) :
    Exact P X (d.load j v) (a.write (put j v.col)) := by
  obtain ⟨rd,eq⟩ := d.typed _ hj v
  have addr := eq.trans (a.issued _ hj v.col).2.2.symm
  have rf := ok.readsFromUnique rd (ok.causeTrans (b.delivered ok j hj v.col) (b.view j hj v))
    ((a.versions v.col).classify ok j hj addr
      (fun i lt same => ok.causeTrans (b.delivered ok i (by omega) v.col)
        (ok.causeTrans (b.view i (by omega) v) (b.protectedRead ok i j lt same hj v v.col)))
      (fun i lt same hi => b.protectedRead ok j i lt same hi v v.col))
  exact ⟨rf,(ok.valueAgreement rd).trans (congrArg P.writeValue rf)⟩

theorem mapped {rows : List Row} (valid : aligned rows) (obs : Observed Q rows)
    (j i : Nat) (lt : j < i) (eq : j%4 = i%4) (hi : i < rows.length)
    (u : U) (seen : d.listed j u) :
    let h := headAt i
    X.readsFrom (Q.poll i) = Q.ack h ∧ P.release (Q.ack h) ∧
    X.cause u (Q.ack h) ∧ (∀ c, X.cause u (a.write (put i c))) ∧
    ∃ v, u = d.load j v ∧ Exact P X u (d.effect j bulkST v.col.val) := by
  have len := valid.1
  obtain ⟨h,_,_,rf,value,rel,fund,leave⟩ := b.reuse ok j i lt eq (by omega)
  have matchH : h = headAt i := value.symm.trans (((obs i hi).2 (by omega)).trans
    (slot valid i hi).2.1)
  subst matchH
  have retire := leave u seen
  refine ⟨rf,rel,retire,fun c => ok.causeTrans retire (fund c),?_⟩
  obtain ⟨v,rfl⟩ := (d.iffLoad j u).mp seen
  exact ⟨v,rfl,by rw [d.issued j (by omega) v.col];exact b.current ok _ (by omega) v⟩

#assert_proof_axioms mapped
#assert_proof_axioms current
end Order
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
