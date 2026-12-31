import FusionTable
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused.Plan.Valid
open CommVerify.EventGraph Prehead Device Trace

variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem headMono (s : Fin 2) {i j : Nat} (lt : i < j) (hj : j < 32) :
    t.head s i < t.head s j := by
  induction j with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,next,_⟩ := h.sides s ⟨k,by omega⟩
    have step : t.head s k < t.head s (k+1) := (next hj).2.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|earlier
    · exact step
    · exact Nat.lt_trans (ih earlier (by omega)) step

theorem tailMono (s : Fin 2) {i j : Nat} (lt : i < j) (hj : j < 32) :
    t.tail s i < t.tail s j := by
  induction j with
  | zero => omega
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,next,_⟩ := h.sides s ⟨k,by omega⟩
    have space : t.tail s k + 50 < (t.wire s (k+1)).pack := (next hj).1
    have step : t.tail s k < t.tail s (k+1) := by unfold tail at *;omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|earlier
    · exact step
    · exact Nat.lt_trans (ih earlier (by omega)) step

theorem hostMono (s : Fin 2) {i j : Nat} (lt : i < j) (hj : j < 64) :
    t.host s i < t.host s j := by
  rcases Nat.eq_or_lt_of_le (show i/2 ≤ j/2 by omega) with eq|earlier
  · unfold host;rw [eq];omega
  · obtain ⟨_,_,_,_,_,_,next,_⟩ := h.sides s ⟨i/2,by omega⟩
    have gap : t.tail s (i/2) + 50 < (t.wire s (i/2+1)).pack := (next (by simp;omega)).1
    have le : t.tail s (i/2+1) ≤ t.tail s (j/2) := by
      rcases Nat.eq_or_lt_of_le (show i/2+1 ≤ j/2 by omega) with e|l
      · rw [e];exact Nat.le_refl _
      · exact Nat.le_of_lt (h.tailMono s l (by omega))
    unfold tail at gap le
    unfold host;omega

-- A retained acquire can be shared with the previous visit when the
-- forwarder stops early. Preserve its actual, possibly larger, tail.
theorem priorToScan (s : Fin 2) (q : Nat) (hq : q < 64) (r : Peer) :
    let k := q/2
    let v := t.visit s r k
    t.tail s k ≤ t.tail s v.offer ∧ t.tail s v.offer < v.observe ∧
    v.observe < v.work ∧ v.work + 210 < v.report ∧ v.report < v.scan ∧ v.scan < t.head s k := by
  obtain ⟨lo,_,hi,acquired,_,started,completed,_,_,_,_,_,_,_,_,_,scan,_,_,done⟩ :=
    (h.visits s r).2 ⟨q/2,by omega⟩
  refine ⟨?_,acquired,started,completed,done,scan⟩
  change q/2 ≤ (t.visit s r (q/2)).offer at lo
  rcases Nat.eq_or_lt_of_le lo with same|lt
  · exact Nat.le_of_eq (congrArg (t.tail s) same)
  · exact Nat.le_of_lt (h.tailMono s lt hi)

theorem wireFacts (s : Fin 2) (q : Nat) (hq : q < 64) :
    let k := q/2
    let j := t.pos s q
    100 < t.host s q ∧ j < 128 ∧ t.owner j = s ∧ t.q j = q ∧
    t.host s q + 15 < t.tail s k ∧ t.tail s k < t.f j ∧
    t.f j + 100 < t.head s k ∧
    (4 ≤ q → t.head s (k-2) + 10 < t.host s q ∧ t.host s q < t.head s (k-1)) := by
  have src : t.origin d s (q/2) := h.sides s ⟨q/2,by omega⟩
  obtain ⟨_,place,domain,pair,late,sent,_,used,_⟩ := src
  obtain ⟨a,b,c,e,g,i⟩ := h.priorToScan s q hq 7
  have div : t.pos s q / 2 = (t.wire s (q/2)).place := by unfold pos;omega
  have rem : t.pos s q % 2 = q%2 := by unfold pos;omega
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold host;omega
  · unfold pos;omega
  · unfold owner;rw [div];exact domain
  · unfold Plan.q;rw [div,pair,rem];omega
  · unfold host tail;omega
  · unfold f;rw [div,sent];omega
  · unfold f;rw [div,sent];omega
  · intro wrap
    obtain ⟨before,after⟩ := used (by omega)
    unfold host;omega

#assert_proof_axioms headMono
#assert_proof_axioms hostMono
#assert_proof_axioms wireFacts
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused.Plan.Valid
