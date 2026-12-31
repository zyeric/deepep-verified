import NTTimely

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
open _root_.W2.Mask
set_option maxHeartbeats 500000
variable {E A V : Type} {P : Program E A V} {X Z : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {s : Nat → E → Prop} {a b r w : E}

def WritePair (P : Program E A V) (quiet : E → Prop) (N : E → Nat) (a b : E) :=
  quiet b ∧ P.access a = .write ∧ P.access b = .write ∧ P.address a=P.address b ∧ N a < N b

/-- Only consecutive writes for which neither initial order nor an
admissible causal path supplies coherence need a separate orientation. -/
def Gaps (P : Program E A V) (quiet : E → Prop) (N : E → Nat)
    (s : Nat → E → Prop) (Z : Execution E V) :=
  ∀ a b, Next (WritePair P quiet N) a b → ¬ compatible s a b →
    ¬ (P.initializes a ∧ ¬ P.initializes b) → ¬ Z.coherence b a

theorem gapsIff (d : Data P X quiet N) (ok : Consistent P Z)
    (links : Links P quiet N s Z) :
    Gaps P quiet N s Z ↔ ∀ i j, quiet j → (Z.coherence i j ↔ X.coherence i j) := by
  constructor
  · intro gaps
    have forward : ∀ i j, WritePair P quiet N i j → Z.coherence i j := by
      apply byNext (L := WritePair P quiet N) (R := Z.coherence) N (fun _ _ h => h.2.2.2.2) (fun _ _ _ => ok.coherenceTrans)
      intro i j step
      obtain ⟨q,wi,wj,eq,lt⟩ := step.1
      by_cases time : compatible s i j
      · exact ok.causalWritesCoherent wi wj eq ((linksIff ok).mp links i j
          ⟨coLocal d q ((d.co i j q).mpr ⟨wi,wj,eq,lt⟩),time⟩)
      by_cases init : P.initializes i ∧ ¬ P.initializes j
      · exact ok.initializationCoherent wi wj eq init.1 init.2
      have ne : i≠j := by
        intro he
        subst j
        exact Nat.lt_irrefl _ lt
      exact (ok.coherenceTotal wi wj eq ne).resolve_right (gaps i j step time init)
    intro i j q
    refine ⟨?_,fun h => forward i j ⟨q,(d.co i j q).mp h⟩⟩
    intro ji
    obtain ⟨wi,wj,eq⟩ := ok.coherenceTyped ji
    have ne : i≠j := by
      intro he
      subst j
      exact ok.coherenceIrrefl _ ji
    rcases d.ok.coherenceTotal wi wj eq ne with hit|rev
    · exact hit
    have qi := (d.closed i j eq).mpr q
    exact False.elim (ok.coherenceIrrefl i (ok.coherenceTrans ji
      (forward j i ⟨qi,(d.co j i qi).mp rev⟩)))
  intro co i j step _ _ rev
  have ij := (d.co i j step.1.1).mpr step.1.2
  exact ok.coherenceIrrefl j (ok.coherenceTrans rev ((co i j step.1.1).mpr ij))

/-- The comparison carries neither a designated reader source nor
a designated read value. Its backing tests use its own actual RF. -/
structure Scheduled (P : Program E A V) (quiet : E → Prop) (N : E → Nat)
    (s : Nat → E → Prop) (Z : Execution E V) : Prop where
  ok : Consistent P Z
  cuts : ∀ k, Consistent (program P (s k)) (execution Z (s k))
  past : ∀ k, Past Z (s k)
  links : Links P quiet N s Z
  gaps : Gaps P quiet N s Z

/-- A strictly newer same-address writer already available at every
appearance of the read, and present alone at some cut. -/
def Early (P : Program E A V) (N : E → Nat) (s : Nat → E → Prop) (r w : E) :=
  P.access w=.write ∧ P.address w=P.address r ∧ N r<N w ∧ compatible s w r ∧ ¬compatible s r w

theorem alternatives (d : Data P X quiet N)
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (z : Scheduled P quiet N s Z) (qr : quiet r) (rd0 : P.access r=.read) :
    Z.readsFrom r=X.readsFrom r ∨ Early P N s r (Z.readsFrom r) := by
  have valid := z.ok
  have req := (linksIff valid).mp z.links
  have atR := d.ok.rfSameAddress rd0
  have after := req _ _ ((timeAtQuiet d qr).mp (retainRead d cuts qr rd0))
  have wr := valid.rfIsWrite rd0
  have addr := valid.rfSameAddress rd0
  by_cases eq : Z.readsFrom r=X.readsFrom r
  · exact .inl eq
  have prev := (gapsIff d valid z.links).mp z.gaps
  rcases d.ok.coherenceTotal wr (d.ok.rfIsWrite rd0) (addr.trans atR.symm) eq with older|later
  · have qs := (d.closed _ _ atR).mpr qr
    exact False.elim (valid.noOlderSource rd0 after ((prev _ _ qs).mpr older))
  have qw := (d.closed _ _ addr).mpr qr
  have lt := ((d.co _ _ qw).mp later).2.2.2
  rw [d.rf _ qr rd0] at lt
  refine .inr ⟨wr,addr,lt,fun k live => (exactRestriction valid).mp (z.cuts k) r live rd0,?_⟩
  intro time
  exact valid.noFutureSource rd0 (req _ _ ⟨commLocal d qw (.fromRead rd0 later),time⟩) rfl

theorem safeRead (d : Data P X quiet N)
    (cuts : ∀ k, Consistent (program P (s k)) (execution X (s k)))
    (z : Scheduled P quiet N s Z) (qr : quiet r) (rd0 : P.access r=.read)
    (window : ∀ w, ¬ Early P N s r w) :
    Z.readsFrom r=X.readsFrom r ∧ Z.readValue r=X.readValue r := by
  have same := (alternatives d cuts z qr rd0).resolve_right (window _)
  exact ⟨same,(z.ok.valueAgreement rd0).trans
      ((congrArg P.writeValue same).trans (d.ok.valueAgreement rd0).symm)⟩

#assert_proof_axioms gapsIff
#assert_proof_axioms alternatives
#assert_proof_axioms safeRead
#print axioms safeRead
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
