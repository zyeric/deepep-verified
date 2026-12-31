import ChainTmaBind
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q.Tma
variable {q : Q} {h : q.Valid} {c : Credit} {d : Input} {v : Values q} {e : q.Ex}

-- Keep ParamLocal's non-TMA obligations and replace its four TMA edges
-- by one receiver, shared across all words, batches and generations.
structure EdgesFor (publish : Prop) (p : Program (Ev q) Cell Nat) (d : Input) (h : q.Valid) (c : Credit) (v : Values q) (e : q.Ex) : Prop where
  ok : Consistent p e
  seen : ∀ a, e.readValue (.see a) = a.val
  cache : c.Matches e
  issued : publish
  first : ∀ j : q.I, ∀ u, (j.val=0 ∨ q.stop (j.val-1)=j.val) →
    e.cause (.see (h.endpoint j)) (.load j u)
  step : ∀ i j : q.I, ∀ u, i.val+1=j.val → e.cause (.load i u) (.load j u)
  last : ∀ j : q.I, ∀ u, j.val+1=q.batch j → e.cause (.load j u) (.pay (h.endpoint j))
  reserve : ∀ k : q.Wrap, ∀ f, e.cause (.poll k) (.put k.val f)
  rx : Receiver e
  deliver : ∀ j f, e.cause (.emit j f) (.fetch j f)
  staged : ∀ j w, v.staged j w = e.readValue (.load j (.x w))
  result : ∀ j, v.result j = compute d (fun u => e.readValue (.load j u)) (fun w => e.readValue (.pull j w))

abbrev Edges (d : Input) (h : q.Valid) (c : Credit) (v : Values q) (e : q.Ex) :=
  EdgesFor (∀ k j f, q.contains k j → e.cause (.put j f) (.post k)) (program d v) d h c v e

namespace Edges

theorem localRun (x : Edges d h c v e) : Local d h c v e :=
  ⟨x.ok,x.seen,x.cache,x.issued,x.first,x.step,x.last,x.reserve,
    x.rx.land,x.rx.ready,x.rx.copy,x.rx.retireNext,x.deliver,x.staged,x.result⟩

-- Use the same concrete serial extension as Plan.witness. Construct the
-- non-TMA edges directly so the receiver witness has this exact projection.
theorem witnessFor (h : q.Valid) (ok : c.fits q) (d : Input) (hd : legal d q)
    (init : Cell → Nat) (early : Nat → Bool) :
    let v : Values q := ⟨init,fun j w => wire d q j (.x w),answer d q⟩
    Edges d h c v ((Credit.plan h ok).serial d v) := by
  intro v
  let t := Credit.plan h ok
  refine ⟨t.consistent d v,h.chosen,?_,?_,?_,?_,?_,?_,Receiver.witnessFor t d v early,
    fun j _ => .inl (Nat.lt_succ_of_le (h.partition j).2.1),fun _ _ => rfl,
    fun j => (compute_ok d hd j).symm⟩
  · intro k j mem
    rw [h.oneScan mem (Classical.choose_spec (h.fromScan j.val))]
    rfl
  · exact fun _ _ _ a => .inl a.2
  · intro j u _
    have := (h.select (h.endpoint j)).isLt
    change t.lt _ _
    simp only [Plan.lt,Plan.clock,Valid.endpoint] at *
    exact .inr ⟨trivial,by omega⟩
  · intro i j u l
    have := h.nondecreasing (i:=i) (j:=j) (by omega)
    change t.lt _ _
    simp only [Plan.lt,Plan.clock]
    omega
  · intro j u _
    change t.lt _ _
    simp only [Plan.lt,Plan.clock,Valid.endpoint]
    exact .inr ⟨trivial,by omega⟩
  · intro k f
    have := t.room k
    change t.lt _ _
    simp only [Plan.lt,Plan.clock]
    omega

theorem witness (h : q.Valid) (ok : c.fits q) (d : Input) (hd : legal d q)
    (init : Cell → Nat) :
    ∃ v : Values q, v.initial=init ∧ ∃ e, Edges d h c v e :=
  ⟨_,rfl,_,witnessFor h ok d hd init (fun _ => false)⟩

#assert_proof_axioms localRun
#assert_proof_axioms witness
end Edges
end Q.Tma

namespace Chain.Walk
open Q.Tma
variable {u : Walk} {p : Streams} {r : Reader}

-- A single trace, micro-order and service clock for this entire walk,
-- chosen before the source domain, RDMA ticket, lane or byte.
theorem Valid.transactions (h : u.Valid p r) (ch : Fin 2) (cap : Nat)
    {read complete reported : u.q.I → Nat}
    (f : ForwardAt u.q (u.source p r ch cap) read complete reported) :
    ∃ (a : Trace u.q 1584) (R : Rel 1584) (service : u.q.I → Fin 1584 → Nat),
      Pipe a R ∧ TxMap u.q R service read complete reported ∧
      ∀ (s : D) (i : Nat),
        i < (p s).length ∧ (get p s i).mask.testBit r.val = true ↔
        ∃ j : u.q.I, u.pos p r j=(s,i) ∧
          (∀ k : u.q.I, u.pos p r k=(s,i) → k=j) ∧
          read j < complete j ∧ complete j < reported j ∧
          (a.incoming j).ordinal = j.val ∧ (a.outgoing j).copy.ordinal = j.val ∧
          (∀ l, a.observed l j = j.val) ∧
          ∀ b : Fin 1584, b ∈ a.serviced j ∧ service j b ≤ read j ∧
            (a.incoming j).source + b.val = offset ch cap s i + b.val ∧
            (a.outgoing j).copy.destination + b.val = inputBase u.q j + b.val := by
  have before := f.forward.beforeFull
  have done := f.forward.finish
  obtain ⟨a,R,service,pipe,tx,pos⟩ := f
  refine ⟨a,R,service,pipe,tx,?_⟩
  intro s i
  rw [h.issued]
  constructor
  · rintro ⟨j,eq⟩
    obtain ⟨x,_,y,_⟩ := pipe.good.generation j 0
    refine ⟨j,eq,fun k same => h.distinct k j (same.trans eq.symm),before j,done j,x,y,
      fun l => (pipe.good.generation j l).2.1,?_⟩
    intro b
    have src := (pos j).1
    simp only [source,eq] at src
    exact ⟨(pipe.good.transaction j).2.2.1 b,(tx.max j).1 b,congrArg (·+b.val) src,
      congrArg (·+b.val) (pos j).2.2⟩
  · rintro ⟨j,eq,_⟩
    exact ⟨j,eq⟩

#assert_proof_axioms Valid.transactions
end Chain.Walk
end CommVerify.DeepEP.Normal
