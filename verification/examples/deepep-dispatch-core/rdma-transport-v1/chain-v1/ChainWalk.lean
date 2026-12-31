import ChainScan
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal.Chain
open CommVerify.EventGraph

structure Walk where
  log : Log
  out : Q.Sample

namespace Walk
abbrev q (u : Walk) := u.out.record.q
def pos (u : Walk) (p : Streams) (r : Reader) (j : u.q.I) :=
  ((hits p r u.log)[j.val]?).getD (0,0)

def binds (u : Walk) (p : Streams) (r : Reader) :=
  let z := hits p r u.log
  spans p r u.out.credit.chunk 0 u.log = true ∧
  (∀ s : D, track s (p s).length 0 0 u.log = true) ∧
  u.log.map Batch.tail = u.q.tails ∧ z.length = u.q.n ∧
  ∀ j : u.q.I, let x := u.pos p r j
    x.1 = u.q.src j ∧ (get p x.1 x.2).token = u.q.token j

instance (u : Walk) (p : Streams) (r : Reader) : Decidable (u.binds p r) := by
  unfold binds;dsimp only;infer_instance

structure Valid (u : Walk) (p : Streams) (r : Reader) : Prop where
  sample : u.out.check
  aligned : u.binds p r

variable {u : Walk} {p : Streams} {r : Reader}
namespace Valid
variable (h : u.Valid p r)
include h

theorem exactVisits (s : D) :
    Merge.project s (examined u.log) = List.range (p s).length := by
  have t := (coverage h.aligned.1 s 0 0 (h.aligned.2.1 s)).2
  simpa [List.range_eq_range'] using t

theorem inspected (s : D) (i : Nat) :
    (s,i) ∈ examined u.log ↔ i < (p s).length := by
  have t := h.exactVisits s
  rw [← List.mem_range,← t]
  simp [Merge.project]

theorem single (s : D) : (Merge.project s (examined u.log)).Nodup := by
  rw [h.exactVisits];exact List.nodup_range

theorem scanFor (s : D) (i : Nat) (hi : i < (p s).length) :
    ∃ b ∈ u.log, b.s=s ∧ b.lo ≤ i ∧ i < b.hi ∧ b.hi ≤ b.upper ∧ b.upper ≤ (p s).length := by
  obtain ⟨b,hb,a⟩ := List.mem_flatMap.mp ((h.inspected s i).mpr hi)
  obtain ⟨k,l,t⟩ := Batch.visit.mp a
  obtain ⟨_,_,lt,en,_⟩ := progress h.aligned.1 b hb
  rw [k] at en
  exact ⟨b,hb,k,l,t,lt,en⟩

theorem hit (j : u.q.I) :
    (hits p r u.log)[j.val]? = some (u.pos p r j) := by
  have lt : j.val < (hits p r u.log).length := by rw [h.aligned.2.2.2.1];exact j.isLt
  simp [pos,List.getElem?_eq_getElem lt]

theorem issued (s : D) (i : Nat) :
    i < (p s).length ∧ (get p s i).mask.testBit r.val = true ↔
      ∃ j : u.q.I, u.pos p r j=(s,i) := by
  have eq : (s,i) ∈ hits p r u.log ↔
      i < (p s).length ∧ (get p s i).mask.testBit r.val = true := by
    rw [hits,List.mem_filter,h.inspected];rfl
  rw [← eq]
  constructor
  · intro mem
    obtain ⟨k,hk,a⟩ := List.getElem_of_mem mem
    let j : u.q.I := ⟨k,by rwa [← h.aligned.2.2.2.1]⟩
    have t := h.hit j
    change (hits p r u.log)[k]? = some _ at t
    rw [List.getElem?_eq_getElem hk,a] at t
    exact ⟨j,(Option.some.inj t).symm⟩
  · rintro ⟨j,eq⟩
    rw [← eq];exact List.mem_of_getElem? (h.hit j)

theorem position (j : u.q.I) :
    let x := u.pos p r j
    x.2 < (p x.1).length ∧ (get p x.1 x.2).mask.testBit r.val=true ∧
      x.1=u.q.src j ∧ (get p x.1 x.2).token=u.q.token j := by
  obtain ⟨a,b⟩ := (h.issued (u.pos p r j).1 (u.pos p r j).2).mpr ⟨j,rfl⟩
  exact ⟨a,b,h.aligned.2.2.2.2 j⟩

theorem target (s : D) (t : Nat) :
    t ∈ selected p r s ↔ t ∈ u.q.targets s := by
  rw [(Q.Record.valid h.sample.1).route.complete]
  constructor
  · intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inside,test⟩ := List.mem_filter.mp hx
    obtain ⟨i,hi,atI⟩ := List.getElem_of_mem inside
    have eq : get p s i = x := by simp [get,List.getElem?_eq_getElem hi,atI]
    obtain ⟨j,hj⟩ := (h.issued s i).mp ⟨hi,eq ▸ test⟩
    have key := h.aligned.2.2.2.2 j
    simp only [hj,eq] at key
    exact ⟨j,key.1.symm,key.2.symm⟩
  · rintro ⟨j,rfl,rfl⟩
    obtain ⟨lt,test,src,tok⟩ := h.position j
    rw [← src,← tok]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨by simp [get,List.getElem?_eq_getElem lt],test⟩,rfl⟩

theorem post (b : Batch) (mem : b ∈ u.log) :
    ∃ old, b.tail=old+(Batch.sent p r b).length ∧
      ∀ i < b.hi, ((Batch.sent p r b).filter (fun x => decide (x.2<i))).length < u.out.credit.chunk := by
  obtain ⟨old,ok⟩ := progress h.aligned.1 b mem
  exact ⟨old,ok.2.2.2.2.1,Batch.minimal ok⟩
end Valid
#assert_proof_axioms Valid.exactVisits
#assert_proof_axioms Valid.target
#assert_proof_axioms Valid.post
end Walk
end CommVerify.DeepEP.Normal.Chain
