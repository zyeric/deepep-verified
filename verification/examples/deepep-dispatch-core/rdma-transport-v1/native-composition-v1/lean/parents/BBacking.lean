import BCombined
import BDefect

/-! An optional premise about actual reads. No physical read-from
relationship is postulated by a statement of numerical equality. -/
namespace Q1.Progress.Native
open Extra.Fifo (applied)
variable {a : Input} {u : Run a} {d : D} {s : S} {t n j i h v m N : Nat}

def Backed (u : Run a) (N : Nat) :=
  ∀ h, h < N → ∀ d s t, Samples a (u.state h) (u.offer h) d s t →
    ∃ p, p ≤ h ∧ applied u d s p = creditRead a (u.state h) (u.offer h) s d

theorem backedFresh (u : Run a) {N} (fresh : ∀ j, j < N → ∀ l, (u.offer j).sample l = none) :
    Backed u N := by
  intro h lt d s t _
  exact ⟨h,Nat.le_refl _,(World.latestLane (u.state h) a (u.offer h) (.credit d s)
    (N9.CoordinatorWindow.Projected.activeLane d) (fresh h lt _)).symm⟩

theorem Witness.exact (w : Witness u d s t n j i h v m) (admitted : Backed u N)
    (lt : n < N) : m = cache u d s t (n+1) := by
  have hn := w.clocks.2
  obtain ⟨p,_,val⟩ := admitted h (by omega) d s v w.asked
  rw [w.value] at val
  have low := w.cover.lower
  have high := w.cover.upper
  have ip : i < p := by
    by_cases le : p ≤ i
    · have bound : applied u d s p ≤ applied u d s i := ((u.grows le).link d s).applied
      omega
    · omega
  have le : applied u d s (i+1) ≤ applied u d s p := ((u.grows ip).link d s).applied
  rw [w.cover.amount.2,val] at le
  exact Nat.le_antisymm le high

theorem preserves (w : Run a) (prior : Backed u n)
    (offers : ∀ k, k < n → w.offer k = u.offer k)
    (states : ∀ k, k ≤ n → w.state k = u.state k)
    (suffix : ∀ k, n ≤ k → ∀ l, (w.offer k).sample l = none) (N : Nat) : Backed w N := by
  intro k _ d s t read
  by_cases earlier : k < n
  · rw [offers k earlier,states k (by omega)] at read ⊢
    obtain ⟨p,le,eq⟩ := prior k earlier d s t read
    refine ⟨p,le,?_⟩
    rw [Extra.Fifo.applied,states p (by omega)]
    exact eq
  · exact ⟨k,Nat.le_refl _,(World.latestLane (w.state k) a (w.offer k) (.credit d s)
      (N9.CoordinatorWindow.Projected.activeLane d) (suffix k (by omega) _)).symm⟩

theorem initialBacking (b : Launch) (c : D) (n : Nat) :
    Backed ((extend b []).channel c) n := by
  apply backedFresh
  intro k _ l
  change ((Pair.choose b k).atChannel c).sample l = none
  unfold Choice.atChannel
  split <;> rfl

theorem remainsBacked {b : Launch} (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (n : Nat) (good : ∀ c, Backed (v.channel c) n) :
    let w := extend b (tape v.offer n)
    Extension Checked b (tape v.offer n) (v.state n) w ∧ ∀ c N, Backed (w.channel c) N := by
  let w := extend b (tape v.offer n)
  have extension := safeExtension (allChannels v cold n)
  have tapeEq : tape w.offer n = tape v.offer n := by
    have eq := extension.keep
    rw [tape_length] at eq
    exact eq
  have same := agrees (v := w) (w := v) rfl cold tapeEq
  refine ⟨extension,fun c => preserves (w.channel c) (good c) ?_ ?_ ?_⟩
  · intro k hk
    have short := (same (k+1) hk).1
    rw [tape_succ,tape_succ] at short
    exact congrArg (fun o : Choice => o.atChannel c) (List.singleton_inj.mp (List.append_inj_right' short rfl))
  · intro k hk
    exact congrFun (same k hk).2 c
  · intro k hk l
    have regular : w.offer k = Pair.choose b k :=
      past (tape v.offer n) (Pair.choose b) (by simpa using hk)
    change ((w.offer k).atChannel c).sample l = none
    rw [regular]
    unfold Choice.atChannel
    split <;> rfl

theorem Trial.Defect.unbacked {c : D} {s : S} {v : Pair.Trace Trial.launch} {i}
    (h : Trial.Defect c s v i) : ¬ Backed (v.channel c) (i+2) := by
  intro all
  obtain ⟨p,_,value⟩ := all (i+1) (Nat.lt_succ_self _) _ _ _ h.asks
  exact (h.noAmount p).1 (value.trans h.sample)

#assert_proof_axioms backedFresh
#assert_proof_axioms Witness.exact
#assert_proof_axioms preserves
#assert_proof_axioms initialBacking
#assert_proof_axioms remainsBacked
#assert_proof_axioms Trial.Defect.unbacked
end Q1.Progress.Native
