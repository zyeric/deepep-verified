import O1Retention

/-!
The forwarding buffer is indexed by the merged copy number, even if
the old and new inputs come from different sources. A new copy is
already enough to delimit the preceding wait. Neither publication nor
receipt of the new row is required. These are control-clock statements.
They do not turn a wait into a device memory-order or visibility edge.
-/
namespace EveningC.Reuse
open Q1.Progress Q1.Progress.Output
open N9.ForwarderBatch (Inputs State Step)
open ForwardCredit (view View)

variable {a : Input} {u : Run a} {d : D} {r : R} {s t : S}
  {q q' j j' b i i' k p l f : Nat}

private theorem freeAtCopy {cfg : Inputs} {x y : State} {slot : Nat}
    (step : Step cfg x (.copyToNvl t q' slot) y) (s : S) :
    (view s x).copied = (view s x).safe := by
  cases step with
  | copy phase _ =>
    simp only [view,phase]
    split <;> simp [View.copied]

theorem closedAtCopy (first : Copy u d r s q j i)
    (next : Copy u d r t q' j' i') (old : j < j') :
    i < i' ∧ q < closed u d r s i' := by
  have earlier := crosses (issuedMono u d r) first.output (Nat.lt_of_lt_of_eq old next.index.symm)
  have decided := Nat.lt_of_lt_of_le first.input.2 ((monotone u d r s).2.1 (i+1) i' earlier)
  exact ⟨earlier,Nat.lt_of_lt_of_eq decided (freeAtCopy (u.emitted next.event) s)⟩

/-- Even without an output publication, a preceding copy from either
source has a unique matching full wait on the original attempt clock. -/
theorem stagingSupply (cold : u.state 0 = World.initial a)
    (first : Copy u d r s q j i) (next : Copy u d r t q' j' i') (old : j < j') :
    ∃ w, i < w ∧ w < i' ∧ Extra.Fifo.Cross (closed u d r s) w q ∧
      u.event d r w = some (.fullWait s q) ∧
      ∀ z, u.event d r z = some (.fullWait s q) → z = w := by
  have zero : closed u d r s 0 = 0 := by rw [closed,Run.owner,cold]; rfl
  obtain ⟨w,lt,cross⟩ := Extra.Fifo.find zero (closedAtCopy first next old).2
  have event := waitAt cross first.hit
  have before : i ≤ w := by
    apply Nat.le_of_not_gt
    intro later
    have le := (monotone u d r s).2.2 (w+1) i later
    exact Nat.not_lt_of_ge (Nat.le_of_eq (copyStep first.event).2.2.2.2.1)
      (Nat.lt_of_lt_of_le cross.2 le)
  refine ⟨w,Nat.lt_of_le_of_ne before ?_,lt,cross,event,?_⟩
  · intro eq
    subst w
    simp [first.event] at event
  · intro z other
    exact Native.Joint.Occurrence.unique
      (u := u) (d := d) (r := r) (s := s) (q := q) (stage := .close)
      ⟨_,other,.wait⟩ ⟨_,event,.wait⟩

theorem stagingCopy (first : Path u d r s q j b i k p l f)
    (next : Copy u d r t q' j' i') (old : j < j') : k < i' :=
  crosses (monotone u d r s).2.2 first.waitCross (closedAtCopy first.copy next old).2

/-- For a peer write we also recover *all* older colliding generations,
not just the previous wrap. The sampled head may lag actual consumption. -/
theorem peerAll (cold : u.state 0 = World.initial a)
    (next : Copy u d r t q' j' i') (old : j < j') (slot : j%4 = j'%4) :
    ∃ s q b i k p l f, Path u d r s q j b i k p l f ∧ f < i' ∧
      j < (u.owner d r i').nvlHead ∧ j/4 < j'/4 := by
  have space := next.space
  have prev : j < taken u d r i' := by omega
  obtain ⟨s,q,b,i,k,p,l,f,_,first⟩ := path cold prev
  exact ⟨s,q,b,i,k,p,l,f,first,first.reuse next old slot⟩

variable {B : Launch} {v : Pair.Trace B} {r' : R} {n m : Nat}
  {x y : Item} {aClock bClock : Clocks}

theorem stagingLine (a : Line v d r n x aClock) (b : Line v d r' m y bClock)
    (ch : x.point.channel = y.point.channel) (eq : r = r')
    (lt : x.point.index < y.point.index) : aClock.wait < bClock.copy := by
  have left := a.path
  rw [ch,eq] at left
  exact stagingCopy left b.path.copy lt

theorem peerCopy (a : Line v d r n x aClock)
    (next : Copy (v.channel x.point.channel) d r t q' j' i')
    (old : x.point.index < j') (slot : x.point.index%4 = j'%4) :
    aClock.finish < i' ∧ x.point.index/4 < j'/4 := by
  have prior := a.path.reuse next old slot
  exact ⟨prior.1,prior.2.2⟩

theorem landingPack {token : Nat} (a : Line v d r n x aClock)
    (next : CreditBridge.Pack (v.channel x.point.channel) x.source token i')
    (hit : token ∈ (B.slice x.point.channel).tokens d x.source)
    (old : x.ticket < (B.slice x.point.channel).ticket d x.source token)
    (slot : x.ticket%4 = (B.slice x.point.channel).ticket d x.source token%4) :
    aClock.wait < i' ∧ x.ticket/4 < (B.slice x.point.channel).ticket d x.source token/4 :=
  a.path.beforePacking next hit old slot

#assert_proof_axioms closedAtCopy
#assert_proof_axioms stagingSupply
#assert_proof_axioms stagingCopy
#assert_proof_axioms stagingLine
#assert_proof_axioms peerAll
#assert_proof_axioms peerCopy
#assert_proof_axioms landingPack
#print axioms stagingLine
#print axioms stagingSupply
#print axioms peerAll
end EveningC.Reuse
