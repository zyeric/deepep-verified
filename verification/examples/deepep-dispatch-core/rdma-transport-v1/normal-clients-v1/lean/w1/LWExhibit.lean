import LWPermanent
import LWHorizon
import W2POSingle
import W2Wrap

/-! One nonempty control witness. Two distinct design questions can be
asked of its same B runs and source. The original supplied carrier is
retained. A second, explicitly tiered realization is kept separate. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 8500000
variable {n : Nat} {h : Provider Wrap.v n} {done : Wrap.v.Finished n}

/-- A clocked alias that actually recurs on all four queues. -/
def Columns (q : Supplied Wrap.input Wrap.fits h done) :=
  ∀ c d, ∃ s e w, ∃ col : Wrap.Column n c d s e w,
    e.key Wrap.B = (s,Wrap.token c) ∧ e.ticket = 4 ∧ e.point.index = 9 ∧
    (e.ticket%4,e.ticket/4) = (0,1) ∧ (e.point.index%4,e.point.index/4) = (1,2) ∧
    Wrap.Reused c d q.source ⟨7,e,col.actual⟩ w ∧
    ∃ i j, EvidenceAt q (d := d) ⟨7,e,col.actual⟩ i w j

theorem columns (q : Supplied Wrap.input Wrap.fits h done) (conf : Wrap.Confirmed q) : Columns q := by
  intro c d
  obtain ⟨s,e,w,col,idx,tkt,slot,reuse,i,j,path,_⟩ := conf.2.2 c d
  exact ⟨s,e,w,col,col.key,col.ticket,idx,tkt,slot,reuse,i,j,evidence q _ path⟩

theorem exhibit :
    ∃ m n, ∃ cut : Cut Wrap.v n, ∃ h : Provider Wrap.v n, ∃ a : Source Wrap.v n Wrap.input,
    ∃ original q : Supplied Wrap.input Wrap.fits h cut.done, ∃ control : ControlAt Wrap.v m n,
      Wrap.Witness h cut.done a ∧ W2PO.Test h cut.done a ∧
      ModelAt Wrap.input Wrap.fits h cut.done a original ∧
      Timeline control original ∧ Columns original ∧
      ModelAt Wrap.input Wrap.fits h cut.done a q ∧
      Timeline control q ∧ Columns q ∧ original.Agree q ∧
      W2.Inversion q ∧ ¬ W2.FitsTime q.source ∧
      ∀ k, ∀ ge : m ≤ k,
        let p := control.supply k
        let endAt := (control.exactCuts k).mp ge
        Calendar q p endAt ∧ ¬ W2.FitsTime (W2.reindex q p endAt).source := by
  obtain ⟨n,cut,fixed,_,h,a,w,po,original,same,conf,_⟩ := W2PO.single
  obtain ⟨m,first⟩ := earliest cut.done
  have control := controlAt cut fixed h first
  obtain ⟨q,model,tier⟩ := W2.witness Wrap.input Wrap.fits h cut.done a
  have check := Wrap.confirm q
  obtain ⟨inv,bad⟩ := W2.temporal q check tier
  refine ⟨m,n,cut,h,a,original,q,control,w,po,modelAt w.1.1 same,
    timeline control original,columns original conf,modelAt w.1.1 model,
    timeline control q,columns q check,original.agree q,inv,bad,?_⟩
  intro k ge
  have c := calendar q (control.supply k) ((control.exactCuts k).mp ge)
  exact ⟨c,fun rescue => bad (c.2.2.2.2.1.mp rescue)⟩

#assert_proof_axioms columns
#assert_proof_axioms exhibit
#print axioms exhibit
end Q1.Progress.Output.Dispatch.Late
