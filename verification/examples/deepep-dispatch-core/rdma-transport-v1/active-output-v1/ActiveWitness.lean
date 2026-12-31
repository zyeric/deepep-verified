import ActiveQueue
set_option maxRecDepth 4096
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Check Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled Image

namespace Four
variable (x : Body) (e : A → Nat)

def order : Order (queue x e) (view x e) where
  drain := E.drain
  exportAt j _ c := by
    change time (.put j c) < time (.drain j)
    simp [time,stamp]
  postAt j _ := ⟨.keep (.publish j) (by simp),by simp [queue,time,stamp];omega⟩
  view j _ v := by
    rw [load]
    change time (.observe (seen j)) < time (.read j v)
    have := bounds v
    simp only [time,stamp,first,seen];split <;> omega
  wait := E.wait
  ready j _ v := by
    rw [load]
    change time (.read j v) < time (.wait j v.lane)
    have := bounds v; simp [time];omega
  joinAt := E.joinAt
  sync j _ l := by
    change time (.wait j l) < time (.joinAt j)
    simp [time]
  pay := by
    intro j h lt hp _
    change paid h at hp
    unfold paid at hp
    refine ⟨.keep (.doneAt (by omega)) (by simp),?_⟩
    change time (.joinAt j) < time (.ack (h/2-1))
    simp only [time,first];split <;> split <;> omega
  issueAt := E.issue
  reserve j _ _ := ⟨.reserve j,by simp only [queue,time,stamp,creditPoll];split <;> omega⟩
  arrive i _ _ c := by
    change time (.issue i) < time (.put i c)
    simp [time,stamp]

-- Active capture includes only the four use classes. A missing release
-- after ticket 1 is necessary: it would not be a store in this graph.
theorem refund (j : Nat) (h : j < 128) :
    (releaseAt j ≠ [] ↔ paid (j+1)) ∧
    (paid (j+1) → kind ((queue x e).ack (j+1)) = .write ∧
      ((prog x e).release ((queue x e).ack (j+1)) ↔ j+1 < 128)) := by
  constructor
  · unfold releaseAt paid endAt; split <;> simp <;> omega
  · intro hp
    unfold paid at hp
    change kind (.ack ((j+1)/2-1)) = .write ∧ ((j+1)/2-1 < 63 ↔ _)
    rw [show (j+1)/2-1 = (j+1)/2-2+1 by omega]
    simp [kind,access];omega

theorem replay {rows : List Row} (valid : aligned rows)
    (i : Nat) (hi : i < rows.length) (s : Span) (hs : s ∈ actual.reads)
    (k : Nat) (live : active s k) :
    let u := (view x e).effect i s k
    let z := rows[i]
    (z.refunds ≠ [] ↔ paid (i+1)) ∧
    ∃ v : Use, s = issue v ∧ k = wordIndex v ∧ Exact (prog x e) (exec x e) u (.put i v.col) ∧
      (exec x e).readValue u = x i v.col ∧
      ∀ t, i < t → i%4 = t%4 → t < rows.length →
        (exec x e).readsFrom (.poll (creditPoll t)) = (queue x e).ack (headAt t) ∧
        (exec x e).cause u ((queue x e).ack (headAt t)) ∧
        ∀ c, (exec x e).cause u (.put t c) := by
  have h : i < 128 := by rwa [← valid.1]
  obtain ⟨v,rfl,rfl⟩ := reverse (template.1 ▸ hs) live
  have rf := (order x e).current (ok x e) i h v
  refine ⟨by rw [(slot valid i hi).2.2.2.1];exact (refund x e i h).1,
    v,rfl,rfl,rf,rf.2,?_⟩
  intro t lt eq ht
  obtain ⟨credit,_,leave,protect,_⟩ := (order x e).mapped (ok x e) valid (observed x e valid)
    i t lt eq ht _ (((view x e).iffLoad i _).mpr ⟨v,rfl⟩)
  exact ⟨credit,leave,protect⟩

theorem both : Observed (queue x e) runA ∧ Observed (queue x e) runB ∧
    Consistent (prog x e) (exec x e) ∧ (view x e).Complete :=
  ⟨observed x e runAOk,observed x e runBOk,ok x e,complete x e⟩

#assert_proof_axioms replay
#assert_proof_axioms both
end Four
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active
