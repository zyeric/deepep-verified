import SiteWitness
set_option maxRecDepth 4096

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

open Pack
def fieldsAt (j : Fin stream.length) := scalar[j.val]'(by rw [← validFields.1]; exact j.isLt)
def traceAt (j : Fin stream.length) := snap[j.val]'(by rw [← validX.2.1]; exact j.isLt)

theorem picks (j : Fin stream.length) :
    Trace.item src stream j.val (itemAt j) (fieldsAt j) := by
  rw [atJ _ j.isLt]
  exact Trace.row validFields j j.isLt

theorem bound (j : Fin stream.length) : j.val < 128 := size ▸ j.isLt

theorem indices (x : Body) (j : Nat) (k : Fin 4) :
    word x j (.idx k : Use).col = (src (itemAt j).1 (itemAt j).2 k).1%4294967296 := by
  simp [word,Use.col,Nat.mod_eq_of_lt k.isLt]
  (repeat' split) <;> first | omega | rfl

def transform (raw bits : Nat) :=
  let id := localize 30 2 (widen raw)
  (id,filterWeight id bits)

theorem compare (j : Fin stream.length) (k : Fin 4) :
    let a := (fieldsAt j).slot k
    let v := src (itemAt j).1 (itemAt j).2 k
    (a.arrived,a.aw) = (v.1%4294967296,v.2) ∧
      transform a.arrived a.aw = (a.localId,a.filtered) ∧ (a.localId,a.filtered) = (a.seen,a.bits) := by
  obtain ⟨_,tok,_,_,_,_,_,_,_,_,cols⟩ := picks j
  obtain ⟨rank,ok,row,_,_⟩ := cols k
  rw [tok] at row
  simp only [Probe.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,sent⟩,sw⟩,got⟩,gw⟩,wide⟩,loc⟩,filtered⟩,si⟩,sb⟩ := ok
  obtain ⟨id,w⟩ := Prod.mk.inj row
  refine ⟨Prod.ext (got.trans (sent.trans (congrArg (· % 4294967296) id)))
    (gw.trans (sw.trans w)),?_,Prod.ext si.symm sb.symm⟩
  simp only [transform,wide,gw,sw,loc,filtered,rank]

variable {x : Body} {e : Execution E Nat}
variable (ok : Consistent (p x) e) (obs : Samples e) (hw : Edges e)
include ok obs hw

theorem operands (j : Fin stream.length) (k : Fin 4) :
    let a := (fieldsAt j).slot k
    let i := e.readValue (.read j (.idx k))
    let w := e.readValue (.read j (.wt k))
    (i,w) = (a.arrived,a.aw) ∧ transform i w = (a.seen,a.bits) := by
  have i := (current ok obs hw j (bound j) (.idx k)).2.trans (indices x j k)
  have w := (current ok obs hw j (bound j) (.wt k)).2.trans (weights x j k)
  have eq : (e.readValue (.read j (.idx k)),e.readValue (.read j (.wt k))) =
      (((fieldsAt j).slot k).arrived, ((fieldsAt j).slot k).aw) := by
    rw [i,w]; exact (compare j k).1.symm
  refine ⟨eq,?_⟩
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
  exact (compare j k).2.1.trans (compare j k).2.2

theorem rest (j : Fin stream.length) (l : Fin 32) :
    let r := traceAt j
    let u := fieldsAt j
    let t := e.readValue (.read j (.x 0))
    e.readValue (.read j (.header l 0)) = u.outSource ∧
    e.readValue (.read j (.header l 1)) = u.outMask ∧
    r.first = t ∧ r.second = t ∧ r.results = [t,t,t,t] ∧
    r.row = place Trace.base stream j ∧ r.pre = j.val%2 ∧ r.post = (j.val+1)%2 := by
  obtain ⟨_,_,sender,_,mask,_,os,om,_⟩ := picks j
  obtain ⟨_,_,pos,_,_,_,_,lo,hi,a,b,c⟩ := Check.each validX j j.isLt
  have at0 : e.readValue (.read j (.x 0)) = mark 0 (tok ids ids) stream[j.val] := by
    refine (current ok obs hw j (bound j) (.x 0)).2.trans ?_
    change mark 0 (tok ids ids) (itemAt j) = _
    rw [atJ _ j.isLt]
  refine ⟨(current ok obs hw j (bound j) (.header l 0)).2.trans (os.trans sender).symm,
    (current ok obs hw j (bound j) (.header l 1)).2.trans (om.trans mask).symm,?_,?_,?_,pos,lo,hi⟩
  · exact a.trans at0.symm
  · exact b.trans at0.symm
  · rw [at0]; exact c

#assert_proof_axioms operands
#assert_proof_axioms rest

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site
