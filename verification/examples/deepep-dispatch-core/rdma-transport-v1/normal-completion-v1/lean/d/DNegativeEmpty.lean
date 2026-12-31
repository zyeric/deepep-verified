import O1Native

/-! An empty output queue can have input work. Keep the report crossing
and its actual following announcement even when the NVL value stays zero. -/
namespace Q1.Progress.Output.DispatchNegative
open Extra.Fifo (Cross report)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {q n : Nat}

theorem zeroState (u : Run a) (empty : a.rows d r = 0) (b : Nat) :
    issued u d r b = 0 ∧ posted u d r b = 0 ∧ taken u d r b = 0 ∧
      pending u d r b = none := by
  have row := (u.sound b).endp d r
  have hi : issued u d r b ≤ a.rows d r := Forward.tail_bound row.reached
  have ring : ((u.state b).endp d r).window.tail ≤ a.rows d r := row.bounds.limit.2.2
  have pub : posted u d r b ≤ a.rows d r := Nat.le_trans (Nat.le_of_eq row.equal.symm) ring
  have used : taken u d r b ≤ a.rows d r := Nat.le_trans (observed u d r b) pub
  rw [empty] at hi ring pub used
  refine ⟨Nat.eq_zero_of_le_zero hi,Nat.eq_zero_of_le_zero pub,Nat.eq_zero_of_le_zero used,?_⟩
  unfold pending
  cases active : ((u.state b).endp d r).copying with
  | none => rfl
  | some m =>
    obtain ⟨lt,le⟩ := row.receipt m active
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt (Nat.le_trans le ring))).elim

theorem zeroLookup {B : Launch} {v : Pair.Trace B} {c : D}
    (cold : v.state 0 = Pair.initial B) (empty : (B.slice c).rows d r = 0)
    (b j : Nat) : recover v d r b ⟨c,j⟩ = none := by
  apply missing cold
  change ¬ j < taken (v.channel c) d r b
  rw [(zeroState (v.channel c) empty b).2.2.1]
  exact Nat.not_lt_zero _

def EmptyLine (u : Run a) (d : D) (r : R) (s : S) (q n : Nat) :=
  ∃ i k z p, i < k ∧ k < z ∧ z < p ∧ p < n ∧
    Native.Inspects u d r s i q ∧ Native.Skips u d r s k q ∧
    Cross (report u d s r) z q ∧ (∀ j, Cross (report u d s r) j q → j = z) ∧
    u.Stores d r s z (report u d s r (z+1)) ∧ u.Announcement d r z p ∧
    u.event d r p = some (.publishNvl 0) ∧ posted u d r p = posted u d r (p+1)

theorem emptyLine (cold : u.state 0 = World.initial a) (done : Complete a (u.cut n))
    (empty : a.rows d r = 0) (lt : q < a.total d s) : EmptyLine u d r s q n := by
  have start : report u d s r 0 = 0 := by rw [report,Run.cut,cold]; rfl
  have high : q < report u d s r n := Nat.lt_of_lt_of_eq lt (done.reports d r s).symm
  obtain ⟨z,zn,cross⟩ := Extra.Fifo.find start high
  obtain ⟨store,_,only⟩ := Extra.Fifo.realStore u d s r cold cross
  obtain ⟨i,k,kz,ins,route⟩ := Native.doneBefore cold store cross.2
  have gap := (u.storeProperties s _ store).2.2.2
  obtain ⟨p,pn,ann⟩ :=
    u.announced (((u.sound (z+1)).endp d r).pending.mpr gap) zn (done.retired d r)
  have publish := ann.2.2.1
  change u.event d r p = some (.publishNvl (issued u d r (z+1))) at publish
  rw [(zeroState u empty (z+1)).1] at publish
  rcases route with ⟨_,ik,skip⟩ | ⟨_,j,_,_,copy,_⟩
  · exact ⟨i,k,z,p,ik,kz,ann.1,pn,ins,skip,cross,only,store,ann,publish,
      (zeroState u empty p).2.1.trans (zeroState u empty (p+1)).2.1.symm⟩
  · have inc : issued u d r (j+1) = issued u d r j + 1 := copy.slot.2.1
    rw [(zeroState u empty (j+1)).1,(zeroState u empty j).1] at inc
    contradiction

/-- A projection retaining a publication only on a strict output-count
increase loses an event on every completed empty queue with incoming work. -/
theorem cannotSuppress (cold : u.state 0 = World.initial a) (done : Complete a (u.cut n))
    (empty : a.rows d r = 0) (work : 0 < a.total d s)
    (log : Nat → Option N9.ForwarderBatch.Event)
    (changed : ∀ i, i < n → log i = some (.publishNvl 0) →
      posted u d r i < posted u d r (i+1)) :
    ∃ i, i < n ∧ u.event d r i = some (.publishNvl 0) ∧ log i ≠ u.event d r i := by
  obtain ⟨_,_,_,p,_,_,_,pn,_,_,_,_,_,_,pub,eq⟩ := emptyLine cold done empty work
  exact ⟨p,pn,pub,fun same => Nat.ne_of_lt (changed p pn (same.trans pub)) eq⟩

#assert_proof_axioms zeroState
#assert_proof_axioms zeroLookup
#assert_proof_axioms emptyLine
#assert_proof_axioms cannotSuppress
#print axioms zeroState
#print axioms zeroLookup
#print axioms emptyLine
#print axioms cannotSuppress
end Q1.Progress.Output.DispatchNegative
