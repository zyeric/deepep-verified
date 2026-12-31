import ODClockMachine

/-! Bind the actual projected loads to the timestamps on this trace.
In particular, a zero can only be emitted for a retirement probe whose
chosen time precedes the positive write. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
open RetireTime (ledger)
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (value clip)
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

variable {B : Launch} {v : Pair.Trace B} {a : Program} {i n : Nat}
    {c d : D} {r : R} {l : L} {b : Scanner}

theorem row_of_probe (live : b.exited = false) (off : b.flags = none)
    (cursor : b.cursor = r.val) : row b = some r := by
  have bound : b.cursor < 8 := by rw [cursor]; exact r.isLt
  have rowEq : (⟨b.cursor,bound⟩ : R) = r := Fin.ext cursor
  simp [row,live,bound,off,rowEq]

def timeAt (v : Pair.Trace B) (a : Program) (i : Nat) (c d : D) (r : R) (l : L) :=
  cut ((v.state i c).scan d) r i (a.clock c d i) l

theorem timeBound (v : Pair.Trace B) (a : Program) (i : Nat) (c d : D) (r : R) (l : L) :
    timeAt v a i c d r l ≤ i := bounded _ _ _ _ _

theorem routeOfScan (follow : Follows v a n) (lt : i < n)
    (site : (v.channel c).site i = .scan d) :
    (a.route i).1 = c ∧ (a.route i).2 = .scan d := by
  change ((v.offer i).atChannel c).site = .scan d at site
  rw [follow i lt] at site
  by_cases home : (a.route i).1 = c
  · refine ⟨home,?_⟩
    simpa [Choice.atChannel,issue,Online.propose,home] using site
  simp [Choice.atChannel,issue,Online.propose,home,fresh] at site

theorem sampleAt (follow : Follows v a n) (lt : i < n)
    (site : (v.channel c).site i = .scan d)
    (atRow : row ((v.state i c).scan d) = some r) (l : L) :
    ((v.channel c).offer i).sample l =
      if 0 < ledger v i c d r ∧ timeAt v a i c d r l < ledger v i c d r
      then some 0 else none := by
  obtain ⟨home,scan⟩ := routeOfScan follow lt site
  change ((v.offer i).atChannel c).sample l = _
  rw [follow i lt]
  simp [Choice.atChannel,issue,Online.propose,stale,home,scan,older,atRow,timeAt]
  split
  · next yes => exact (ite_eq_left yes).symm
  · next no => exact (ite_eq_right no).symm

private theorem clipped {k t : Nat} {now past : Bool}
    (current : now = true ↔ 0 < k)
    (history : past = true ↔ 0 < k ∧ k ≤ t) :
    clip now.toNat 0 (if 0 < k ∧ t < k then some 0 else none) = past.toNat := by
  by_cases hit : 0 < k
  · rw [current.mpr hit]
    rcases Nat.lt_or_ge t k with low | high
    · have off : past = false := Bool.eq_false_iff.mpr fun h =>
        Nat.not_le_of_lt low (history.mp h).2
      rw [ite_eq_left ⟨hit,low⟩,off]
      rfl
    rw [ite_eq_right (fun h => Nat.not_lt_of_ge high h.2),history.mpr ⟨hit,high⟩]
    rfl
  have off : now = false := Bool.eq_false_iff.mpr fun h => hit (current.mp h)
  have prior : past = false := Bool.eq_false_iff.mpr fun h => hit (history.mp h).1
  rw [off,prior,ite_eq_right (fun h => hit h.1)]
  rfl

theorem effective (init : v.state 0 = Pair.initial B) (follow : Follows v a n)
    (lt : i < n) (site : (v.channel c).site i = .scan d)
    (atRow : row ((v.state i c).scan d) = some r)
    (ask : AtRead (v.channel c) i (.retired d r) l) :
    (v.channel c).values i (.retired d r) l =
      (Word.retired d r).value ((v.channel c).cut (timeAt v a i c d r l)) := by
  rw [value ask,site,sampleAt follow lt site atRow l]
  exact clipped (RetireTime.positive init)
    ((RetireTime.records init i c d r).2 _ (timeBound v a i c d r l))

theorem seenBefore (init : v.state 0 = Pair.initial B)
    (follow : Follows v a n) (lt : i < n)
    (site : (v.channel c).site i = .scan d)
    (atRow : row ((v.state i c).scan d) = some r)
    (hit : ((v.channel c).offer i).sample l = some 0)
    {t : Nat} (le : t ≤ timeAt v a i c d r l) :
    ((v.state t c).ports d r).retired = false := by
  rw [sampleAt follow lt site atRow l] at hit
  split at hit
  · next h =>
    apply Bool.eq_false_iff.mpr
    intro yes
    have low := ((RetireTime.records init i c d r).2 t
      (Nat.le_trans le (timeBound v a i c d r l))).mp yes
    exact Nat.not_lt_of_ge (Nat.le_trans low.2 le) h.2
  contradiction

#assert_proof_axioms row_of_probe
#assert_proof_axioms timeBound
#assert_proof_axioms routeOfScan
#assert_proof_axioms sampleAt
#assert_proof_axioms effective
#assert_proof_axioms seenBefore
#print axioms sampleAt
#print axioms effective
#print axioms seenBefore
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
