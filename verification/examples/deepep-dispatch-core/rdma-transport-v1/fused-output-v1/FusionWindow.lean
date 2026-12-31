import FusionGraph
import FusionScan
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan.Valid
variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem newer (b : Bank) {i j : Nat} (a : t.enabled b i) (c : t.enabled b j)
    (eq : cell b i = cell b j) (lt : i < j) : t.tick b i < t.tick b j := by
  cases b <;> simp only [enabled,cell,tick] at *
  · omega
  · exact Nat.add_lt_add_right (h.hostMono 0 lt c) _
  · exact Nat.add_lt_add_right (h.hostMono _ lt c) _
  · have := (h.advances lt c).1;omega
  · have := (h.advances lt c).1;omega
  · have := (h.advances lt c).2;omega
  · omega
  · exact h.tailMono _ lt c
  · exact h.headMono _ lt c
  · exact (h.reportMono _ _ lt c.1).2 a.2
  · omega
  · exact h.signals lt c
  · exact h.receipts lt c.1 a.2

theorem effect {b i u l} (hit : Issued t b i u l) : t.window b i u := by
  induction hit with
  | input s q c bound _ =>
    have start := (h.wireFacts s q bound).1
    exact ⟨bound,show 1 < t.host s q by omega,fun _ lt _ eq => False.elim ((Nat.ne_of_lt lt) eq)⟩
  | peer q c bound =>
    refine ⟨bound,show t.host 0 q+3 < t.host 0 q+8 by omega,?_⟩
    intro j lt hj eq
    obtain ⟨_,_,_,_,a,b,c,_⟩ := h.wireFacts 0 q bound
    have m := h.reuseAfter 0 7 lt (show q%4=j%4 from eq) hj
    obtain ⟨_,_,_,_,prev,release⟩ := h.priorToScan 0 q bound 7
    change t.host 0 q + 8 < t.host 0 j + 3
    obtain ⟨_,_,_,g,_,_⟩ := h.priorToScan 0 q bound 7
    have st := h.priorToScan 0 q bound 7
    omega
  | inspect s a q _ bound =>
    have x := (h.wireFacts s q bound).2.2.2.2.1
    obtain ⟨le,rd,start,done,_,_⟩ := h.priorToScan s q bound a
    simp only [inspectTime]
    refine ⟨bound,show t.host s q+13 < _ by omega,?_⟩
    intro j lt hj eq
    have m := h.reuseAfter s a lt eq hj
    change _ < t.host s j+13
    split <;> first | omega | split <;> omega
  | fetch s q c bound =>
    obtain ⟨_,_,_,_,a,b,c,_⟩ := h.wireFacts s q bound
    refine ⟨bound,show t.host s q+13 < _ by omega,?_⟩
    intro j lt hj eq
    have hj' : j < 64 := hj
    have same : q%4=j%4 := eq
    have grant := ((h.wireFacts s j hj').2.2.2.2.2.2.2 (by omega)).1
    have le : t.head s (q/2) ≤ t.head s (j/2-2) := by
      rcases Nat.eq_or_lt_of_le (show q/2 ≤ j/2-2 by omega) with he|hl
      · rw [he];exact Nat.le_refl _
      exact Nat.le_of_lt (h.headMono s hl (by omega))
    change _ < t.host s j+13
    omega
  | forward j c bound =>
    refine ⟨bound,show t.f j+20 < t.f j+60 by omega,?_⟩
    intro k lt hk _
    have := (h.advances lt hk).1
    change _ < t.f k+20;omega
  | recv j v bound =>
    obtain ⟨lo,_,hi,_,_,start,_,_,_,_,done,before⟩ := h.control j bound
    have ord : t.signal (j/2) ≤ t.signal (t.ends (j/2)) := by
      rcases Nat.eq_or_lt_of_le lo with eq|lt
      · exact Nat.le_of_eq (congrArg t.signal eq)
      exact Nat.le_of_lt (h.signals lt hi)
    have late : lag v ≤ 60 := by cases v <;> decide +revert
    refine ⟨bound,show t.f j+70 < _ by omega,?_⟩
    intro m lt hm eq
    change j%4=m%4 at eq
    change m < 128 at hm
    obtain ⟨_,_,_,_,_,_,_,_,leave,_,_,_⟩ := h.control j bound
    obtain ⟨_,_,_,_,_,_,_,reserve,_,_,_,_⟩ := h.control m hm
    have paid := h.grantAt m (by omega) hm
    have x := h.atJ m hm
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,wrap⟩ := x
    have a := (wrap (by omega)).1
    have mono : t.ack (t.ends (j/2)) ≤ t.ack (t.grant m/2-1) := by
      have small := h.control (m-4) (by omega)
      have g : t.grant m/2-1 = t.ends ((m-4)/2) := by
        rw [show (m-4)/2=m/2-2 by omega];omega
      rw [g]
      by_cases same : j/2 = (m-4)/2
      · rw [same];exact Nat.le_refl _
      have rel : t.ends (j/2) ≤ t.ends ((m-4)/2) := by
        have := (h.control j bound).2.1
        omega
      rcases Nat.eq_or_lt_of_le rel with he|hl
      · rw [he];exact Nat.le_refl _
      exact Nat.le_of_lt (h.receipts hl small.2.2.1 (h.control j bound).2.2.2.1)
    change _ < t.f m+70
    omega
  | take j w bound =>
    refine ⟨bound,show t.r j+20 < t.r j+61 by omega,?_⟩
    intro k lt hk _
    have := (h.advances lt hk).2
    change _ < t.r k+20;omega
  | final j k bound =>
    have g := h.control j bound
    have := Sink.rangeAt k
    exact ⟨bound,show t.r j+Sink.writeAt k < 2000002 by omega,
      fun _ lt _ eq => False.elim ((Nat.ne_of_lt lt) eq)⟩
  | tail j bound =>
    have m := h.control j bound
    refine ⟨m.2.2.1,m.2.2.2.2.2.1,?_⟩
    intro k lt hk _
    change k < 64 at hk
    have b := m.2.2.2.2.2.2.1 (by omega)
    rcases Nat.eq_or_lt_of_le lt with eq|le
    · rw [← eq];exact b
    exact Nat.lt_trans b (h.signals le hk)
  | head j lo bound =>
    obtain ⟨_,lt,fixed,begin,_,next,_⟩ := h.grantAt j lo bound
    refine ⟨⟨by omega,fixed⟩,begin,?_⟩
    intro k later hk _
    change k < 64 ∧ t.paid k at hk
    have b := next (by omega)
    rcases Nat.eq_or_lt_of_le later with eq|le
    · rw [← eq];exact b
    have ord := h.receipts later hk.1 fixed
    have a := h.control (2*(t.grant j/2-1+1)) (by omega)
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at a
    have comp : t.ack (t.grant j/2-1+1) ≤ t.ack k := by
      obtain ⟨_,hi,_,fixed,recT,_⟩ := a
      unfold seen at recT
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at recT
      unfold ack;rw [recT]
      rcases Nat.eq_or_lt_of_le (Nat.le_trans hi le) with he|hl
      · rw [he];exact Nat.le_refl _
      exact Nat.le_of_lt (h.receipts hl hk.1 fixed)
    exact Nat.lt_of_lt_of_le b comp
  | permit s q lo bound =>
    obtain ⟨a,b⟩ := (h.wireFacts s q bound).2.2.2.2.2.2.2 lo
    refine ⟨show q/2-2 < 32 by omega,show t.head s (q/2-2) < _ by omega,?_⟩
    intro k lt hk _
    change k < 32 at hk
    by_cases eq : q/2-1=k
    · change _ < t.head s k;rw [← eq];omega
    exact Nat.lt_trans (by omega : t.host s q-5 < t.head s (q/2-1)) (h.headMono s (by omega) hk)
  | visible s a k hk =>
    obtain ⟨_,_,b,lo,high,_⟩ := (h.visits s a).2 ⟨k,hk⟩
    refine ⟨b,lo,?_⟩
    intro j lt hj _
    change j < 32 at hj
    have u := high (by exact Nat.lt_of_le_of_lt lt hj)
    rcases Nat.eq_or_lt_of_le lt with eq|le
    · rw [← eq];exact u
    exact Nat.lt_trans u (h.tailMono s le hj)
  | readReport s a k hk live =>
    obtain ⟨_,bound,fixed,more,_,later⟩ := (h.scanFacts s a k hk).2.2.2.2.2 live
    exact ⟨⟨bound,fixed⟩,more,fun j lt hj _ => later j lt hj.1⟩
  | readRetired s a k hk done =>
    have z := (h.scanFacts s a k hk).2.2.2.2.1 done
    rw [h.lastEq s a k hk] at z
    exact ⟨rfl,z,fun _ lt eq _ => False.elim (Nat.ne_of_gt lt eq)⟩

#assert_proof_axioms effect
end Plan.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
