import AMKernel

/-! Characterize actual conflicts between two readers and their stores
in the same cell. Generation is meaningful only after fixing a location.
No order is assumed between readers of the same generation. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Consistent Program)
open EveningC (Read)
set_option maxHeartbeats 5000000

variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {r w s z : E} {i j a b : Nat}

/-- Includes read-from against the other generation, and both possible
directions of a read/write conflict. -/
structure Generations (P : Program E A Nat) (X : Execution E Nat)
    (r w s z : E) (i j : Nat) : Prop where
  address : P.address w = P.address z
  alias : P.address r = P.address s
  writer : w = z ↔ i = j
  source : X.readsFrom r = z ↔ i = j
  storeBefore : X.cause w z ↔ i < j
  reuse : X.cause r z ↔ i < j
  supply : X.cause w s ↔ i ≤ j
  co : X.coherence w z ↔ i < j
  distinct : i ≠ j → (X.cause r s ↔ i < j)

theorem generations (ok : Consistent P X) (left : Read P X r w a)
    (right : Read P X s z b)
    (addr : P.address w = P.address z)
    (same : i = j → w = z)
    (forward : i < j → X.cause r z) (back : j < i → X.cause s w) :
    Generations P X r w s z i j := by
  have l (lt : i < j) := ok.causeTrans left.earlier (forward lt)
  have h (gt : j < i) := ok.causeTrans right.earlier (back gt)
  have ident : w = z ↔ i = j := by
    refine ⟨fun eq => ?_,same⟩
    rcases Nat.lt_trichotomy i j with lt|eq0|gt
    · exact (ok.causeIrrefl w (eq.symm ▸ l lt)).elim
    · exact eq0
    exact (ok.causeIrrefl z (eq ▸ h gt)).elim
  have ord : X.cause w z ↔ i < j := by
    refine ⟨fun edge => ?_,l⟩
    exact Nat.lt_of_not_ge fun ge => (Nat.eq_or_lt_of_le ge).elim
      (fun e => ok.causeIrrefl z (same e.symm ▸ edge))
      (fun gt => ok.causeIrrefl w (ok.causeTrans edge (h gt)))
  have cw (lt : i < j) := ok.causalWritesCoherent left.write right.write addr (l lt)
  have cz (gt : j < i) := ok.causalWritesCoherent right.write left.write addr.symm (h gt)
  refine ⟨addr,left.same.symm.trans (addr.trans right.same),ident,?_,ord,
    ⟨fun step => ord.mp (ok.causeTrans left.earlier step),forward⟩,?_,?_,?_⟩
  · rw [left.source,ident]
  · refine ⟨fun step => Nat.le_of_not_lt fun gt =>
      ok.causeIrrefl w (ok.causeTrans step (back gt)),?_⟩
    intro le
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · rw [same eq]
      exact right.earlier
    exact ok.causeTrans (l lt) right.earlier
  · refine ⟨?_,cw⟩
    intro edge
    exact Nat.lt_of_not_ge fun ge => (Nat.eq_or_lt_of_le ge).elim
      (fun e => ok.coherenceIrrefl z (same e.symm ▸ edge))
      (fun gt => ok.coherenceIrrefl w (ok.coherenceTrans edge (cz gt)))
  intro ne
  refine ⟨fun step => ?_,fun lt => ok.causeTrans (forward lt) right.earlier⟩
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact lt
  exact (ok.causeIrrefl r
    (ok.causeTrans step (ok.causeTrans (back gt) left.earlier))).elim

variable {D C : Type} {Q : Program D C Nat} {Y : Execution D Nat}
    {r' w' s' z' : D}

structure Agreement (P : Program E A Nat) (X : Execution E Nat)
    (Q : Program D C Nat) (Y : Execution D Nat) (r w s z : E) (a b c d : D) : Prop where
  cells : P.address r = P.address s ∧ Q.address a = Q.address c
  writers : w = z ↔ b = d
  source : X.readsFrom r = z ↔ Y.readsFrom a = d
  ww : X.cause w z ↔ Y.cause b d
  rw : X.cause r z ↔ Y.cause a d
  wr : X.cause w s ↔ Y.cause b c
  co : X.coherence w z ↔ Y.coherence b d
  rr : w ≠ z → (X.cause r s ↔ Y.cause a c)

theorem Generations.compare (left : Generations P X r w s z i j)
    (right : Generations Q Y r' w' s' z' i j) :
    Agreement P X Q Y r w s z r' w' s' z' := by
  refine ⟨⟨left.alias,right.alias⟩,left.writer.trans right.writer.symm,
    left.source.trans right.source.symm,left.storeBefore.trans right.storeBefore.symm,
    left.reuse.trans right.reuse.symm,left.supply.trans right.supply.symm,
    left.co.trans right.co.symm,?_⟩
  intro diff
  have ne := mt left.writer.mpr diff
  exact (left.distinct ne).trans (right.distinct ne).symm

/-- On any paired restrictions which contain these endpoints, the
agreement is about the actual restricted relations. -/
theorem Generations.cut {live : E → Prop} (g : Generations P X r w s z i j)
    (lr : live r) (lw : live w) (ls : live s) (lz : live z) :
    Generations (_root_.W2.Mask.program P live) (_root_.W2.Mask.execution X live)
      r w s z i j := by
  refine ⟨g.address,g.alias,g.writer,g.source,?_,?_,?_,?_,?_⟩
  · exact ⟨fun step => g.storeBefore.mp step.2.2,fun lt => ⟨lw,lz,g.storeBefore.mpr lt⟩⟩
  · exact ⟨fun step => g.reuse.mp step.2.2,fun lt => ⟨lr,lz,g.reuse.mpr lt⟩⟩
  · exact ⟨fun step => g.supply.mp step.2.2,fun le => ⟨lw,ls,g.supply.mpr le⟩⟩
  · exact ⟨fun step => g.co.mp step.2.2,fun lt => ⟨lw,lz,g.co.mpr lt⟩⟩
  exact fun ne => ⟨fun step => (g.distinct ne).mp step.2.2,
    fun lt => ⟨lr,ls,(g.distinct ne).mpr lt⟩⟩

#assert_proof_axioms generations
#assert_proof_axioms Generations.compare
#assert_proof_axioms Generations.cut
#print axioms generations
end Q1.Progress.Output.Dispatch.Late.Night.AM
