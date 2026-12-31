import DProviders
import DControl

/-! Link an actual successful receive to its first strict tail publication.
A row's own publication may precede the publication defining the observed
batch endpoint. Equal-value stores remain deliberately unidentifiable. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
open Q1.Progress.Evening (AtRead Birth)
set_option maxRecDepth 32768
set_option maxHeartbeats 2100000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {r : R} {e : Item}
  {x : Clocks} {ch : D → Chain.Channel}

structure Release (v : Pair.Trace B) (n : Nat) (d : D) (r : R) (e : Item) (x : Clocks)
    (stop t : Nat) : Prop where
  line : Line v d r n e x
  bounds : x.publish ≤ t ∧ t < x.read ∧ x.read < n
  channel : (v.offer t).channel = e.point.channel
  asks : AtRead (v.channel e.point.channel) x.read (.nvlTail d r) 0
  birth : Birth (v.channel e.point.channel) x.read (.nvlTail d r) 0 (t+1)
  exactValue : (v.channel e.point.channel).values x.read (.nvlTail d r) 0 = stop
  landed : posted (v.channel e.point.channel) d r (t+1) = stop
  event : (v.channel e.point.channel).event d r t = some (.publishNvl stop)
  stale : stop ≠ posted (v.channel e.point.channel) d r x.read ↔
    ∃ k, t+1 ≤ k ∧ k < x.read ∧ posted (v.channel e.point.channel) d r k <
      posted (v.channel e.point.channel) d r (k+1)

private theorem agree {a : Input} (u : Run a) (d : D) (r : R) (i : Nat) :
    (Word.nvlTail d r).value (u.cut i) = posted u d r i :=
  ((u.sound i).endp d r).equal

theorem releaseAt (h : Q1.Progress.Evening.Provider v n) (done : Done v n)
    (row : Line v d r n e x) {stop : Nat}
    (batch : stop = taken (v.channel e.point.channel) d r (x.finish+1)) :
    ∃ t, Release v n d r e x stop t ∧ ∀ k, Release v n d r e x stop k → k = t := by
  let c := e.point.channel
  let u := v.channel c
  let val := u.values x.read (.nvlTail d r) 0
  have read : Start u d r x.read stop := by
    rw [batch]
    exact row.path.receive
  have lt := row.path.order.2.2.2.2
  have ended := row.ended
  have rn := Nat.lt_trans lt ended
  have full : taken u d r n = (B.slice c).rows d r := ((done c).windows d r).2.1
  have bound : taken u d r x.read < (B.slice c).rows d r := by
    rw [← full]
    have more := takenMono u d r (x.finish+1) n ended
    exact Nat.lt_of_lt_of_le read.before (Nat.le_trans (Nat.le_of_eq batch) more)
  have ask : AtRead (v.channel c) x.read (.nvlTail d r) 0 := by
    rw [AtRead,read.site,World.asks]
    exact ite_eq_left ⟨rfl,read.free,bound⟩
  obtain ⟨j,birth,uniq,_⟩ := h.words.lookup rn ask
  have eq : posted u d r j = val := (agree u d r j).symm.trans birth.value
  have past : val ≤ posted u d r x.read := eq ▸ postedMono u d r j x.read birth.earlier
  have value : val = stop := (Nat.min_eq_left past).symm.trans read.value.symm
  have reached : e.point.index < posted u d r j := by
    rw [eq,value]
    exact Nat.lt_of_lt_of_eq row.path.finish.2 batch.symm
  have before : x.publish < j := crosses (postedMono u d r) row.path.publish reached
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ before)
  | succ t =>
    obtain ⟨tr,co,strict⟩ := birth.writer
    rw [agree,agree] at strict
    have event := postedAt (u := u) (d := d) (r := r) (i := t) (j := posted u d r t)
      ⟨Nat.le_refl _,strict⟩
    have endp := eq.trans value
    refine ⟨t,⟨row,⟨Nat.le_of_lt_succ before,tr,rn⟩,co,ask,birth,value,endp,?_,?_⟩,?_⟩
    · exact event.1.trans (congrArg (fun z => some (N9.ForwarderBatch.Event.publishNvl z))
        (event.2.2.symm.trans endp))
    · have same := birth.stale
      simp only [agree] at same
      change stop ≠ posted u d r x.read ↔ _
      rw [← value]
      exact same
    · intro k other
      exact Nat.succ.inj (uniq (k+1) other.birth)

theorem release (h : Q1.Progress.Evening.Provider v n) (done : Done v n)
    (row : Timetable v n d ch r e x) :
    let stop := ((ch e.point.channel).queue r).stop e.point.index
    ∃ t, Release v n d r e x stop t ∧ ∀ k, Release v n d r e x stop k → k = t :=
  releaseAt h done row.line row.batch

#assert_proof_axioms releaseAt
#assert_proof_axioms release
#print axioms release
end Q1.Progress.Output.Dispatch
