import NTWindow
import EVByteRedirect

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
open _root_.W2.Mask
set_option maxHeartbeats 500000
variable {E A V : Type} {P : Program E A V} {X Z : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {s : Nat → E → Prop} {a b r w : E}

theorem clipValid (d : Data P X quiet N) (past : ∀ k, Past X (s k))
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k))) :
    Scheduled P quiet N s (clipped (extend P X quiet N) s) := by
  have ok := canKeep d past
  have links : Links P quiet N s (clipped (extend P X quiet N) s) :=
    fun _ _ e => ⟨added e.1.1,e.1.2⟩
  exact ⟨ok,fun k => (exactRestriction ok).mpr ((exactRestriction d.ok).mp (cuts k)),
    clippedPast _ _,links,(gapsIff d ok links).mpr (fun _ _ _ => Iff.rfl)⟩

/-- A later ticket that the schedule allows can actually replace this
plain read. The one comparison execution keeps every other read, all
write orders and the exact same maximal compatible causal relation. -/
theorem install (d : Data P X quiet N) (past : ∀ k, Past X (s k))
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (qr : quiet r) (rd0 : P.access r=.read) (plain : ¬P.acquire r) (early : Early P N s r w) :
    let T := clipped (extend P X quiet N) s
    let U := redirect P T r w
    Scheduled P quiet N s U ∧ U.cause=T.cause ∧ U.coherence=X.coherence ∧
      U.readsFrom r=w ∧ U.readValue r=P.writeValue w ∧ U.readsFrom r≠X.readsFrom r ∧
      ∀ i, i≠r → U.readsFrom i=X.readsFrom i ∧ U.readValue i=X.readValue i := by
  intro T U
  obtain ⟨wr,addr,lt,back,notAfter⟩ := early
  have prior := clipValid d past cuts
  have permit : ¬T.cause r w := fun edge => notAfter edge.2
  have ok : Consistent P U := by
    apply redirectUnder prior.ok wr addr (.inr ⟨plain,permit⟩)
    intro i later edge
    obtain ⟨_,_,same⟩ := d.ok.coherenceTyped (show X.coherence w i from later)
    have qi := (d.closed _ _ (same.symm.trans addr)).mpr qr
    have laterN := ((d.co w i qi).mp later).2.2.2
    have l := ((timeAtQuiet d qr).mp edge).1
    rcases l.order with less|⟨sameN,_,_⟩ <;> omega
  have hw := redirected P T r w
  have unique : U.readsFrom r≠X.readsFrom r := by
    intro bad
    have eq := d.rf _ qr rd0
    rw [← bad,show U.readsFrom r=w from hw.1] at eq
    omega
  refine ⟨⟨ok,?_,prior.past,prior.links,prior.gaps⟩,rfl,rfl,hw.1,hw.2,unique,elsewhere P T r w⟩
  intro k
  apply (exactRestriction ok).mpr
  intro i live rdI
  by_cases eq : i=r
  · subst i
    rw [show U.readsFrom r=w from hw.1]
    exact back k live
  rw [show U.readsFrom i=T.readsFrom i from (elsewhere P T r w i eq).1]
  exact (exactRestriction d.ok).mp (cuts k) i live rdI

theorem possible (d : Data P X quiet N) (past : ∀ k, Past X (s k))
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (qr : quiet r) (rd0 : P.access r=.read) (plain : ¬P.acquire r) (w : E) :
    (∃ T, Scheduled P quiet N s T ∧ T.readsFrom r=w) ↔
      w=X.readsFrom r ∨ Early P N s r w := by
  constructor
  · rintro ⟨T,ok,rfl⟩
    exact alternatives d cuts ok qr rd0
  rintro (rfl|hit)
  · exact ⟨_,clipValid d past cuts,rfl⟩
  have one := install d past cuts qr rd0 plain hit
  exact ⟨_,one.1,one.2.2.2.1⟩

theorem forcedIff (d : Data P X quiet N) (past : ∀ k, Past X (s k))
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (qr : quiet r) (rd0 : P.access r=.read) (plain : ¬P.acquire r) :
    (∀ T, Scheduled P quiet N s T →
      T.readsFrom r=X.readsFrom r ∧ T.readValue r=X.readValue r) ↔
    ∀ w, ¬ Early P N s r w := by
  constructor
  · intro all w early
    have one := install d past cuts qr rd0 plain early
    exact one.2.2.2.2.2.1 (all _ one.1).1
  exact fun window _ ok => safeRead d cuts ok qr rd0 window

#assert_proof_axioms clipValid
#assert_proof_axioms install
#assert_proof_axioms possible
#assert_proof_axioms forcedIff
#print axioms forcedIff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
