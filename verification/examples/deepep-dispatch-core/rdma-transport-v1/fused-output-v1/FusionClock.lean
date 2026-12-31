import FusionTable
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan.Valid
variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem atJ (j : Nat) (hj : j < 128) : t.point d rs j :=
  h.hits ⟨j,hj⟩

theorem identity (j : Nat) (hj : j < 128) :
    t.q j < 64 ∧ t.pos (t.owner j) (t.q j) = j ∧
    let z := rs[j]'(by have := h.ledger.size;omega)
    z.domain = (t.owner j).val ∧ z.q = t.q j ∧
    z.target = 128*(t.owner j).val + t.q j ∧
    z.tag = 0x3f001080 + 1024*(t.owner j).val + t.q j ∧
    z.tailValue = 2*t.ends (j/2)+2 ∧ z.grant = t.grant j ∧
    z.refunds = (if j+1 = 2*t.ends (j/2)+2 then
      [⟨if j=127 then 9 else 10,480,101660,4⟩] else []) := by
  have a := h.atJ j hj
  unfold point at a
  rw [List.getElem?_eq_getElem (by have := h.ledger.size;omega)] at a
  obtain ⟨ds,q,b,i,o,k,l,g,r,_⟩ := a
  exact ⟨b,i,ds,q,o,k,l,g,r⟩

theorem control (j : Nat) (hj : j < 128) :
    let k := j/2
    let p := t.ends k
    k ≤ p ∧ p ≤ k+1 ∧ p < 64 ∧ t.ends p = p ∧
    t.seen j = (t.batch p).recv ∧
    t.signal p < t.seen j ∧ (p+1 < 64 → t.seen j < t.signal (p+1)) ∧
    (t.batch k).reserve + 100 < t.f j ∧ t.r j + 90 < t.ack p ∧
    t.ack p < 2000000 ∧
    t.f j + 90 < t.signal k ∧ t.seen j ≤ t.r j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lo,hi,b,fixed,v,u,n,before,_,ret,endAt,_⟩ := h.atJ j hj
  exact ⟨lo,hi,b,fixed,v,u,n,by unfold f;omega,ret,endAt,by unfold f signal;omega,by unfold seen r;omega⟩

theorem stepNvl (j : Nat) (hj : j+1 < 128) :
    t.f j + 90 < t.f (j+1) ∧ t.r j + 90 < t.r (j+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,next,_⟩ := h.atJ j (by omega)
  exact next hj

theorem advances {i j : Nat} (lt : i < j) (hj : j < 128) :
    t.f i + 90 < t.f j ∧ t.r i + 90 < t.r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨f,r⟩ := h.stepNvl j hj
    by_cases eq : i = j
    · subst i; exact ⟨f,r⟩
    obtain ⟨a,b⟩ := ih (by omega) (by omega)
    omega

theorem signals {i j : Nat} (lt : i < j) (hj : j < 64) : t.signal i < t.signal j := by
  have := (h.advances (i:=2*i) (j:=2*j) (by omega) (by omega)).1
  simp only [f,signal,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at *
  omega

theorem receipts {i j : Nat} (lt : i < j) (hj : j < 64) (pi : t.paid i) :
    t.ack i < t.ack j := by
  have m := (h.advances (i:=2*i) (j:=2*j) (by omega) (by omega)).2
  simp only [r,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at m
  unfold paid at pi
  rw [pi] at m
  have b := (h.control (2*j) (by omega)).1
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at b
  unfold ack;omega

theorem grantAt (j : Nat) (lo : 4 ≤ j) (hj : j < 128) :
    let k := t.grant j/2-1
    t.grant j = 2*k+2 ∧ k < j/2 ∧ t.paid k ∧
    t.ack k < t.permit j ∧ t.permit j ≤ (t.batch (j/2)).reserve ∧
    (k+1 < 64 → t.permit j < t.ack (k+1)) ∧
    2*(j/2)+2 ≤ t.grant j + 4 ∧
    (if 2*(j/2) - t.grant (j-2) < 3 then
       t.permit j = t.permit (j-2) ∧ t.grant j = t.grant (j-2)
     else t.permit j = (t.batch (j/2)).reserve) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,wrap⟩ := h.atJ j hj
  obtain ⟨eq,lt,fixed,prev,n,m,guard⟩ := wrap lo
  have bound := (h.control (j-4) (by omega)).1
  rw [show (j-4)/2=j/2-2 by omega] at bound
  exact ⟨by omega,lt,fixed,prev,n,m,by omega,guard⟩

#assert_proof_axioms grantAt
end Plan.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
