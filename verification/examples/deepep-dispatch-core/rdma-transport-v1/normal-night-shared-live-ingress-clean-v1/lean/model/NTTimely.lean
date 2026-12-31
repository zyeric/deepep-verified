import EVByteTimed
import EVByteHeight

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
open _root_.W2.Mask
set_option maxHeartbeats 500000
variable {E A V : Type} {P : Program E A V} {X Z : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {s : Nat → E → Prop} {a b c : E}

/-- Form the order on the full event set before taking its covers.
A potential middle event has to fit both intervals of the schedule. -/
def Timely (P : Program E A V) (quiet : E → Prop) (N : E → Nat)
    (s : Nat → E → Prop) (a b : E) :=
  Local P quiet N a b ∧ compatible s a b

def Next (R : E → E → Prop) (a b : E) :=
  R a b ∧ ¬ ∃ m, R a m ∧ R m b

theorem Timely.chain (x : Timely P quiet N s a b) (y : Timely P quiet N s b c) :
    Timely P quiet N s a c :=
  ⟨x.1.trans y.1,fun k present => x.2 k (y.2 k present)⟩

/-- A natural rank bounds the depth of interpolation, even for an infinite type. -/
theorem byNext {L R : E → E → Prop} (f : E → Nat)
    (rise : ∀ i j, L i j → f i < f j)
    (tr : ∀ i j k, R i j → R j k → R i k)
    (edge : ∀ i j, Next L i j → R i j) :
    ∀ i j, L i j → R i j := by
  have step (n : Nat) : ∀ i j, f j - f i ≤ n → L i j → R i j := by
    induction n with
    | zero =>
      intro i j le ij
      have := rise i j ij
      omega
    | succ n ih =>
      intro i j le ij
      by_cases mid : ∃ k, L i k ∧ L k j
      · obtain ⟨k,ik,kj⟩ := mid
        have a0 := rise i k ik
        have b0 := rise k j kj
        exact tr i k j (ih i k (by omega) ik) (ih k j (by omega) kj)
      exact edge i j ⟨ij,mid⟩
  exact fun i j => step _ i j (Nat.le_refl _)

def Links (P : Program E A V) (quiet : E → Prop) (N : E → Nat)
    (s : Nat → E → Prop) (Z : Execution E V) :=
  ∀ i j, Next (Timely P quiet N s) i j → Z.cause i j

theorem linksIff (ok : Consistent P Z) :
    Links P quiet N s Z ↔ ∀ i j, Timely P quiet N s i j → Z.cause i j :=
  ⟨byNext (height P N) (fun _ _ hit => ascend hit.1) (fun _ _ _ => ok.causeTrans),
    fun keep i j hit => keep i j hit.1⟩

theorem timeAtQuiet (d : Data P X quiet N) (qb : quiet b) :
    (clipped (extend P X quiet N) s).cause a b ↔ Timely P quiet N s a b :=
  ⟨fun h => ⟨(atQuiet d qb).mp h.1,h.2⟩,fun h => ⟨added h.1,h.2⟩⟩

/-- Restriction commutes with the compatible order. A global link
ending in this cut stays a link. No assumption of monotone cuts. -/
theorem timeAtCut (k : Nat) :
    Timely (program P (s k)) quiet N s a b ↔ s k b ∧ Timely P quiet N s a b :=
  ⟨fun h => ⟨(localAt.mp h.1).2.1,(localAt.mp h.1).2.2,h.2⟩,
    fun h => ⟨localAt.mpr ⟨h.2.2 k h.1,h.1,h.2.1⟩,h.2.2⟩⟩

theorem nextAtCut (k : Nat) :
    Next (Timely (program P (s k)) quiet N s) a b ↔
      s k b ∧ Next (Timely P quiet N s) a b := by
  constructor
  · rintro ⟨ab,short⟩
    obtain ⟨live,edge⟩ := (timeAtCut k).mp ab
    refine ⟨live,edge,?_⟩
    rintro ⟨m,am,mb⟩
    exact short ⟨m,(timeAtCut k).mpr ⟨mb.2 k live,am⟩,(timeAtCut k).mpr ⟨live,mb⟩⟩
  rintro ⟨live,edge,short⟩
  refine ⟨(timeAtCut k).mpr ⟨live,edge⟩,?_⟩
  rintro ⟨m,am,mb⟩
  exact short ⟨m,((timeAtCut k).mp am).2,((timeAtCut k).mp mb).2⟩

theorem linksAtCut (links : Links P quiet N s Z) (k : Nat) :
    Links (program P (s k)) quiet N s (execution Z (s k)) := by
  intro i j step
  obtain ⟨live,hit⟩ := (nextAtCut k).mp step
  exact ⟨hit.1.2 k live,live,links i j hit⟩

#assert_proof_axioms Timely.chain
#assert_proof_axioms byNext
#assert_proof_axioms linksIff
#assert_proof_axioms timeAtQuiet
#assert_proof_axioms timeAtCut
#assert_proof_axioms nextAtCut
#assert_proof_axioms linksAtCut
#print axioms nextAtCut
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
