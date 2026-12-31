import O1Ledger

/-! Recover the receiver's scatter ordinal by counting actual earlier
source tags in the merged output prefix. A skip contributes no tag. -/
namespace Q1.Progress.Output
open N9.CoordinatorWindow (hits)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {q j i n : Nat}

def tags (xs : List Mark) (s : S) := xs.countP fun m => m.source == s

private theorem pushed {h : Mark} (g : stamp n (u.event d r n) = some h) :
    ∃ slot, u.event d r n = some (.copyToNvl h.source h.ticket slot) := by
  cases eq : u.event d r n with
  | none => rw [eq] at g; contradiction
  | some ev =>
    rw [eq] at g
    cases ev <;> try contradiction
    simp only [stamp,Option.some.injEq] at g
    subst h
    exact ⟨_,rfl⟩

theorem tagCount (cold : u.state 0 = World.initial a) (d r n) :
    ∀ s, tags (log u d r n) s = hits (a.cfg d r) s (chose u d r s n) := by
  induction n with
  | zero =>
    intro s
    rw [choice,Run.owner,cold]
    rfl
  | succ n ih =>
    have total := sum u d r n
    have next := sum u d r (n+1)
    have inc (s) := Forward.hits_mono (a.cfg d r) s
      ((monotone u d r s).2.1 n (n+1) (Nat.le_succ _))
    have left := inc 0
    have right := inc 1
    intro s
    rw [append,tags,List.countP_append,← tags,ih]
    cases g : stamp n (u.event d r n) with
    | none =>
      have same : issued u d r (n+1) = issued u d r n := by
        rw [← logSize cold,← logSize cold,append,g]
        simp
      simp only [Option.toList,List.countP_nil,Nat.add_zero]
      rcases two s with rfl|rfl <;> omega
    | some m =>
      obtain ⟨slot,e⟩ := pushed g
      obtain ⟨hit,now,after,_,_,_,rise⟩ := copyStep e
      have grew : hits (a.cfg d r) m.source (chose u d r m.source (n+1)) =
          hits (a.cfg d r) m.source (chose u d r m.source n) + 1 := by
        rw [now,after,hits,hit];rfl
      rcases two m.source with q0|q1
      · rw [q0] at grew
        rcases two s with rfl|rfl <;> simp [q0] <;> omega
      · rw [q1] at grew
        rcases two s with rfl|rfl <;> simp [q1] <;> omega

theorem Copy.atPrefix (cold : u.state 0 = World.initial a) (copy : Copy u d r s q j i)
    (le : i ≤ n) : (log u d r n).take j = log u d r i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => rw [Nat.add_zero,← copy.index,← logSize cold,List.take_length]
  | succ k ih =>
    rw [Nat.add_succ,append,List.take_append_of_le_length,ih]
    rw [logSize cold,← copy.index]
    exact issuedMono u d r i (i+k) (Nat.le_add_right _ _)

theorem Actual.ordinal {B : Launch} {v : Pair.Trace B} {e : Item}
    (cold : v.state 0 = Pair.initial B) (h : Actual v d r n e) :
    base B d r e.source e.point.channel +
      tags ((ledger (v.channel e.point.channel) d r n).take e.point.index) e.source =
      e.row B d r := by
  obtain ⟨_,_,_,_,_,fn,last⟩ := h.lifetime cold
  have ord := last.order
  rw [ledger,List.take_take,Nat.min_eq_left (Nat.le_of_lt h.consumed),
    h.action.atPrefix (congrFun cold _) (by omega),tagCount (congrFun cold _),
    (copyStep h.action.event).2.1]
  rfl

#assert_proof_axioms tagCount
#assert_proof_axioms Actual.ordinal
end Q1.Progress.Output
