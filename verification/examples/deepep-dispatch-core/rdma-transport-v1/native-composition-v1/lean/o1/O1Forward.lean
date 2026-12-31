import O1Channel
import O1NativeReplay

/-! Join the Channel history projections and the actual delivery. -/
namespace Q1.Progress.Output.Port
open CommVerify.DeepEP.Normal
open Native.Joint (Occurrence atInspect atClose)
variable {B : Launch} {v : Pair.Trace B} {n m : Nat} {e : Item} {d : D} {r : R} {x : Clocks}

theorem coincide (h : Line v d r m e x)
    (y : Packet v e.point.channel d e.source n e.ticket) :
    y.token = e.token ∧ y.tx.admit = x.pack ∧ y.acquire = x.acquire ∧ y.mark = x.mark ∧
      y.send = x.send ∧ y.tx.posted = x.land ∧ (y.rx r).inspect = x.inspect ∧
      (y.reader r).close = x.wait ∧ x.wait < (y.rx r).report ∧ (y.rx r).report < n := by
  obtain ⟨t,a,b,c⟩ := y.history.install.unique h.installation
  have seq := (y.reader r).actual.path
  obtain ⟨p,l⟩ := h.wire.unique ⟨seq.endpoint,seq.submit,seq.clocks.1,seq.covers,seq.post⟩
  have i := Occurrence.unique ⟨_,h.path.inspect,.inspect _ _⟩ (atInspect seq.inspect)
  have k := Occurrence.unique ⟨_,h.path.wait,.wait⟩ (atClose seq.route)
  exact ⟨t,a,b,c,p.symm,l.symm,i.symm,k.symm,Nat.lt_of_le_of_lt (Nat.le_of_eq k) seq.clocks.2.2.2.1,
    seq.clocks.2.2.2.2⟩

theorem fromTurns (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B)
    (done : v.Finished n) (schedule : All.UsesTurns v) (c d) (walk : R → Chain.Walk) :
    let w := sheet cold (Native.Joint.atEnd cold done) c d
    let a := channel w walk
    ∀ s, a.forward s ∧ a.copied s (grants v c d s n) ∧
      ∀ g ∈ grants v c d s n, ∀ r, ∀ i : a.T s, i.val < g.1 → (a.rx r s i).report < g.2 := by
  have paid : Native.Backed (v.channel c) n := by
    apply Native.backedFresh
    intro i _ l
    rw [schedule c,All.cycle_eq]
    split <;> rfl
  let w := sheet cold (Native.Joint.atEnd cold done) c d
  exact fun s => ⟨forward w walk s,copied w walk cold paid s,reportBound w walk cold s⟩

#assert_proof_axioms coincide
#assert_proof_axioms fromTurns
#print axioms coincide
#print axioms fromTurns
end Q1.Progress.Output.Port
