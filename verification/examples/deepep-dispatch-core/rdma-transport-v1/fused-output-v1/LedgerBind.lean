import LedgerOld
import LedgerA
import LedgerB
import LedgerC
import LedgerD

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph Prehead Device Check Trace
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled
open Pack
set_option maxRecDepth 16384

-- The baseline block shares the exact previous data, including
-- both eight-reader slices and the complete observed scalar arrays.
theorem baseline : Old.data =
    ⟨hs0,hs1,ss0,ss1,bs0,bs1,Sampled.measured,periods,snap,scalar⟩ := rfl

theorem recaptured : Sink.Joined C.rows C.entry ∧ Sink.Joined D.rows D.entry :=
  ⟨Sink.join (Four.instantiate C.alignedRows C.entryLength),
   Sink.join (Four.instantiate D.alignedRows D.entryLength)⟩

-- RDMA admission samples are separate from the downstream NVL head.
-- Even when the *consumer* merges two NVL publications, a retained
-- RDMA admission still names the scanned credit for that source.
def admissions (d : LedgerData) :=
  Trace.retained d.hs0 ∧ Trace.retained d.hs1

instance (d : LedgerData) : Decidable (admissions d) := by unfold admissions; infer_instance

theorem retainedHeads : admissions Old.data ∧ admissions A.data ∧ admissions B.data ∧
    admissions C.data ∧ admissions D.data := by decide +kernel

-- Tie the unshortened RDMA offer to the independently reconstructed
-- two-hit NVL period. A hit at the truncation point need not exhaust it.
def Supplied (d : LedgerData) :=
  ∀ b ∈ d.periods, let o := Device.route d.bs0 d.bs1 b.source 7
    Device.offered o b.lo = b.upto ∧ Device.offered o (b.lo+1) = b.upto

instance (d : LedgerData) : Decidable (Supplied d) := by unfold Supplied;infer_instance

theorem Supplied.offerAt {d : LedgerData} (h : Supplied d) (k q n : Nat) (s : Fin 2)
    (sample : (d.periods[k]?).map (fun w => (w.source,w.lo,w.upto)) = some (s,2*(q/2),n)) :
    Device.offered (Device.route d.bs0 d.bs1 s 7) q = n := by
  obtain ⟨b,hb,eq⟩ := Option.map_eq_some_iff.mp sample
  obtain ⟨src,idx,upper⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have val := h b (List.mem_of_getElem? hb)
  rw [← src,← upper]
  rcases (show q = b.lo ∨ q = b.lo + 1 by omega) with e|e
  · rw [e];exact val.1
  · rw [e];exact val.2

set_option maxHeartbeats 10000000
theorem Old.supply : Supplied Old.data := by decide +kernel
#assert_proof_axioms Old.supply
theorem A.supply : Supplied A.data := by decide +kernel
#assert_proof_axioms A.supply
theorem B.supply : Supplied B.data := by decide +kernel
#assert_proof_axioms B.supply
theorem C.supply : Supplied C.data := by decide +kernel
#assert_proof_axioms C.supply
theorem D.supply : Supplied D.data := by decide +kernel
#assert_proof_axioms D.supply
#assert_proof_axioms Supplied.offerAt

namespace LedgerOK
variable {d : LedgerData} {rs : List Row} (h : LedgerOK d rs)
include h

theorem replayFields : Trace.Meets Sampled.src (jobs d.measured 7) d.snap d.scalar :=
  Trace.replay h.validX h.validFields

theorem cursorRow (j : Nat) (hj : j < rs.length) (hg : j < (jobs d.measured 7).length) :
    rs[j].target = place Trace.base (jobs d.measured 7) j :=
  (h.atTicket j hj hg).2.2.2.1.trans (Check.each h.validX j hg).2.2.1

theorem controls (j : Nat) (hj : j < rs.length) (hg : j < (jobs d.measured 7).length) :
    let z := rs[j]
    let r := d.snap[j]'(h.validX.2.1 ▸ hg)
    z.domain = (Four.producer z).val ∧ z.grant = r.head ∧ z.tailValue = r.tail ∧
    r.pre = j%2 ∧ r.post = (j+1)%2 ∧ z.tag = r.second ∧
    r.results = [z.tag,z.tag,z.tag,z.tag] ∧ (4 ≤ j →
      z.tag ≠ mark 0 (tok ids ids) ((jobs d.measured 7)[j-4]'(by omega))) := by
  obtain ⟨_,source,_,_,grant,tail,tag⟩ := h.atTicket j hj hg
  obtain ⟨_,_,_,_,_,_,_,pre,post,first,second,output⟩ := Check.each h.validX j hg
  rw [h.pick j hj hg] at source
  have original := tag.trans first
  refine ⟨source,grant,tail,pre,post,original.trans second.symm,?_,?_⟩
  · rw [original];exact output
  · intro wrap
    rw [original.trans second.symm]
    exact Check.rejects Trace.inject h.validX (h.pair.unique 7) j hg wrap

-- Rebind every actual TopK operand to this launch's (domain,q) pair.
-- Narrowing, sign extension, local expert remapping and zeroing the
-- other weights must reach the same readback as the selected row.
theorem fields (j : Nat) (hj : j < rs.length) (hg : j < (jobs d.measured 7).length)
    (k : Fin 4) :
    let z := rs[j]
    let v := (d.scalar[j]'(h.validFields.1 ▸ hg)).slot k
    let inPair := Sampled.src (Four.producer z) z.q k
    (v.arrived,v.aw) = (inPair.1%4294967296,inPair.2) ∧
    transform v.arrived v.aw = (v.localId,v.filtered) ∧
    (v.localId,v.filtered) = (v.seen,v.bits) ∧
    (v.seen,v.bits) = (Sink.expected z (.id k),Sink.expected z (.wt k)) := by
  have m := Trace.row h.validFields j hg
  rw [h.pick j hj hg] at m
  obtain ⟨lt,tok,_,_,_,_,_,_,_,_,cols⟩ := m
  obtain ⟨rank,ok,row,_,_⟩ := cols k
  rw [tok] at row
  simp only [Probe.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,sent⟩,sw⟩,got⟩,gw⟩,wide⟩,loc⟩,filtered⟩,si⟩,sb⟩ := ok
  obtain ⟨id,w⟩ := Prod.mk.inj row
  have idBits := got.trans (sent.trans (congrArg (· % 4294967296) id))
  have weight := gw.trans (sw.trans w)
  let v := (d.scalar[j]'(h.validFields.1 ▸ hg)).slot k
  have eq : transform v.arrived v.aw = (v.localId,v.filtered) := by
    simp only [v,transform,wide,gw,sw,loc,filtered,rank]
  have out : (v.localId,v.filtered) = (v.seen,v.bits) := Prod.ext si.symm sb.symm
  refine ⟨Prod.ext idBits weight,eq,out,(eq.trans out).symm.trans ?_⟩
  have cast := Pack.cast _ (Image.Payload.signed (Four.producer rs[j]) ⟨rs[j].q,lt⟩ k)
  let field := Sampled.src (Four.producer rs[j]) rs[j].q k
  change v.arrived = field.1 % 4294967296 at idBits
  change v.aw = field.2 at weight
  change Pack.widen (field.1 % 4294967296) = field.1 at cast
  unfold transform
  rw [idBits,weight,cast]
  rfl

#assert_proof_axioms fields
#assert_proof_axioms controls
#assert_proof_axioms cursorRow
#assert_proof_axioms replayFields
end LedgerOK
#assert_proof_axioms baseline
#assert_proof_axioms recaptured
#assert_proof_axioms retainedHeads
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
