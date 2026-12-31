import ParamResult
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q
variable {q : Q} {h : q.Valid} {c : Credit} {d : Input} {v : Values q} {e : q.Ex}

-- Only the end of the issuing scan and the first ticket of the receiving
-- batch require local publication and import. Other edges follow in this model.
structure Local (d : Input) (h : q.Valid) (c : Credit) (v : Values q) (e : q.Ex) : Prop where
  ok : Consistent (program d v) e
  seen : ∀ a, e.readValue (.see a) = a.val
  cache : c.Matches e
  issued : ∀ k j f, q.contains k j → e.cause (.put j f) (.post k)
  first : ∀ j : q.I, ∀ u, (j.val=0 ∨ q.stop (j.val-1)=j.val) →
    e.cause (.see (h.endpoint j)) (.load j u)
  step : ∀ i j : q.I, ∀ u, i.val+1=j.val → e.cause (.load i u) (.load j u)
  last : ∀ j : q.I, ∀ u, j.val+1=q.batch j → e.cause (.load j u) (.pay (h.endpoint j))
  reserve : ∀ k : q.Wrap, ∀ f, e.cause (.poll k) (.put k.val f)
  land : ∀ j w, e.cause (.load j (.x w)) (.fill j w)
  ready : ∀ j w, e.cause (.fill j w) (.pull j w)
  copy : ∀ j w, e.cause (.pull j w) (.emit j (.x w))
  retireNext : ∀ i j : q.I, ∀ w, i.val+1=j.val → e.cause (.pull i w) (.fill j w)
  deliver : ∀ j f, e.cause (.emit j f) (.fetch j f)
  staged : ∀ j w, v.staged j w = e.readValue (.load j (.x w))
  result : ∀ j, v.result j = compute d (fun u => e.readValue (.load j u)) (fun w => e.readValue (.pull j w))

namespace Local
variable (l : Local d h c v e)
include l

theorem publish (j : q.I) (k : q.Scan) (f : F) (lt : j.val < q.top k) :
    e.cause (.put j f) (.post k) := by
  obtain ⟨i,mem⟩ := h.fromScan j
  have post := l.issued i j f mem
  rcases Nat.lt_trichotomy i.val k.val with a|a|a
  · exact l.ok.causeTrans post (l.ok.programOrderCausal a)
  · rwa [← Fin.ext a]
  · exact False.elim (Nat.not_le_of_gt lt (Nat.le_trans (h.preceding k i a) mem.1))

theorem inbound (j : q.I) (u : Use) : e.cause (.see (h.endpoint j)) (.load j u) := by
  obtain ⟨n,hn⟩ := j
  induction n with
  | zero => exact l.first _ _ (.inl rfl)
  | succ n ih =>
    by_cases eq : q.stop n = n+1
    · exact l.first _ _ (.inr eq)
    let i : q.I := ⟨n,by omega⟩
    have lo : n < q.stop n := (h.partition i).1
    have s : h.endpoint ⟨n+1,hn⟩ = h.endpoint i :=
      Subtype.ext ((h.partition i).2.2.2.1 (show n+1 < q.stop n by omega))
    rw [s]
    exact l.ok.causeTrans (ih i.isLt) (l.step i _ u rfl)

theorem run (ok : c.fits q) : Run d h v e := by
  refine ⟨l.ok,l.seen,?_,l.publish,l.inbound,l.step,l.last,l.reserve,l.land,l.ready,l.copy,
    l.retireNext,l.deliver,l.staged,l.result⟩
  intro j
  obtain ⟨k,hit⟩ := h.fromScan j.val
  rw [l.cache k j hit]
  exact (Credit.funded ok k j hit).2

theorem agreement (ok : c.fits q) (k : q.Scan) (i j : q.Wrap)
    (a : q.contains k i.val) (b : q.contains k j.val) :
    e.readsFrom (.poll i) = e.readsFrom (.poll j) := by
  obtain ⟨x,px,hx,_⟩ := Credit.actual (l.run ok) l.cache k i a
  obtain ⟨y,py,hy,_⟩ := Credit.actual (l.run ok) l.cache k j b
  rw [px,py,Subtype.ext (hx.trans hy.symm)]

end Local

theorem project (r : Run d h v e) (m : c.Matches e) : Local d h c v e :=
  ⟨r.ok,r.seen,m,fun k j f a => r.publish j k f a.2,fun j u _ => r.inbound j u,r.step,
    r.last,r.reserve,r.land,r.ready,r.copy,r.retireNext,r.deliver,r.staged,r.result⟩

theorem localResult (a : Sample) (ok : a.check) (d : Input) (hd : legal d a.record.q) :
    let q := a.record.q
    let h := Record.valid ok.1
    (∀ init, ∃ v : Values q, v.initial=init ∧ ∃ e, Local d h a.credit v e) ∧
    (∀ v e, Local d h a.credit v e → ∀ s t, t ∈ q.targets s ↔ Correct d a.record.p e s t) := by
  intro q h
  constructor
  · intro init
    obtain ⟨v,iv,e,r,m⟩ := Credit.witness h ok.2.2 d hd init
    exact ⟨v,iv,e,project r m⟩
  · exact fun _ _ x => (x.run ok.2.2).exactly (Record.prefixOK ok.1) hd

#assert_proof_axioms Local.agreement
#assert_proof_axioms localResult
end Q
end CommVerify.DeepEP.Normal
