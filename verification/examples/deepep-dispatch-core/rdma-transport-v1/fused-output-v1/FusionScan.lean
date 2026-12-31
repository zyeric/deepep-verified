import FusionWire
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused.Plan.Valid
open CommVerify.EventGraph Prehead Device Trace

variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem reuseAfter (s : Fin 2) (r : Peer) {i j : Nat} (lt : i < j) (same : i%4 = j%4)
    (hj : j < 64) :
    let v := t.visit s r (i/2)
    v.report < v.scan ∧ v.scan < t.head s (j/2-2) ∧ t.head s (j/2-2)+10 < t.host s j := by
  obtain ⟨_,_,_,_,done,scan⟩ := h.priorToScan s i (by omega) r
  obtain ⟨_,_,_,_,_,_,_,grant⟩ := h.wireFacts s j hj
  refine ⟨done,?_,(grant (by omega)).1⟩
  rcases Nat.eq_or_lt_of_le (show i/2 ≤ j/2-2 by omega) with eq|later
  · rw [← eq];exact scan
  · exact Nat.lt_trans scan (h.headMono s later (by omega))

-- The two adjacent ticket pairs may refer to the same instruction.
-- Strict increase begins only at the end of a real report.
theorem step (s : Fin 2) (r : Peer) (i : Nat) (hi : i+1 < 32) :
    let v := t.visit s r i
    let w := t.visit s r (i+1)
    v.last = w.last ∧ v.report ≤ w.report ∧
    (v.doneAt = i → v.report < w.report) := by
  have b : t.boundary d s r i := (h.visits s r).2 ⟨i,by omega⟩
  have succ : t.boundary d s r (i+1) := (h.visits s r).2 ⟨i+1,hi⟩
  obtain ⟨_,_,_,_,_,_,_,lo,_,_,final,_,pair,full,part,_⟩ := b
  obtain ⟨_,_,_,_,_,_,work,_,_,_,endNext,_,_,_,nextPart,_⟩ := succ
  obtain ⟨retired,cmp⟩ := pair hi
  refine ⟨retired,?_⟩
  split at cmp
  · rename_i same
    have miss : r ≠ 7 := fun eq => Nat.ne_of_lt same (full eq).symm
    rw [← final,← endNext,part miss,nextPart miss,cmp.2.2]
    exact ⟨Nat.le_refl _,fun eq => False.elim (Nat.ne_of_lt same ((part miss).trans eq).symm)⟩
  · have strict : (t.visit s r i).report < (t.visit s r (i+1)).report := by
      have before := cmp.1
      omega
    exact ⟨Nat.le_of_lt strict,fun _ => strict⟩

theorem reportMono (s : Fin 2) (r : Peer) {i j : Nat} (lt : i < j) (hj : j < 32) :
    (t.visit s r i).report ≤ (t.visit s r j).report ∧
    ((t.visit s r i).doneAt = i → (t.visit s r i).report < (t.visit s r j).report) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := (h.step s r j hj).2
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|earlier
    · rw [eq];exact step
    obtain ⟨prior,strict⟩ := ih earlier (by omega)
    exact ⟨Nat.le_trans prior step.1,fun done => Nat.lt_of_lt_of_le (strict done) step.1⟩

theorem lastEq (s : Fin 2) (r : Peer) (i : Nat) (hi : i < 32) :
    (t.visit s r i).last = (t.visit 0 r 0).last := by
  induction i with
  | zero => exact h.together s r
  | succ i ih => exact (h.step s r i hi).1.symm.trans (ih (by omega))

-- For an active sample the recorded end is a real report and every
-- subsequent report is later. For a retired sample every report is
-- before the common retirement event of this warp, across both sources.
theorem scanFacts (s : Fin 2) (r : Peer) (k : Nat) (hk : k < 32) :
    let v := t.visit s r k
    let ss := if s = 0 then d.ss0 else d.ss1
    let n := v.sampled - 1
    (ss[k]?).map (fun a => (a.1,(a.2[r.val]?).getD none)) =
      some (2*k+2,if v.sampled = 0 then none else some (2*v.sampled)) ∧
    v.report < v.scan ∧ v.scan < t.head s k ∧
    (∀ i, i < 32 → (t.visit s r i).last = v.last ∧ (t.visit s r i).report < v.last) ∧
    (v.sampled = 0 → v.last < v.scan) ∧
    (v.sampled ≠ 0 → k ≤ n ∧ n < 32 ∧ (t.visit s r n).doneAt = n ∧
      (t.visit s r n).report < v.scan ∧ v.scan < v.last ∧
      ∀ j, n < j → j < 32 → v.scan < (t.visit s r j).report) := by
  have b : t.boundary d s r k := (h.visits s r).2 ⟨k,hk⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sample,credit,_,cut,done⟩ := b
  refine ⟨sample,done,credit,?_,?_,?_⟩
  · intro i hi
    have other : t.boundary d s r i := (h.visits s r).2 ⟨i,hi⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last,_⟩ := other
    have eq := (h.lastEq s r i hi).trans (h.lastEq s r k hk).symm
    exact ⟨eq,eq ▸ last⟩
  · intro zero
    rw [ite_eq_left zero] at cut
    exact cut
  · intro nz
    rw [ite_eq_right nz] at cut
    obtain ⟨lo,hi,real,prior,before,next⟩ := cut
    refine ⟨by omega,by omega,real,prior,before,?_⟩
    intro j lt hj
    rcases Nat.eq_or_lt_of_le (show (t.visit s r k).sampled ≤ j by omega) with eq|later
    · rw [← eq];exact next (by omega)
    · exact Nat.lt_of_lt_of_le (next (by omega)) (h.reportMono s r later hj).1

#assert_proof_axioms reuseAfter
#assert_proof_axioms reportMono
#assert_proof_axioms scanFacts
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused.Plan.Valid
