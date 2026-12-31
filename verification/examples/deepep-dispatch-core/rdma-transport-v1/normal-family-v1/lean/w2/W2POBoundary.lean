import W2PORelay
import DInterpose

/-! The actual tagged products of D. Before detects which layer contains
B.emit. PO and Link have a strictly different component invariant. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

section Tags
variable {I : Type} (f : I → Graph)

theorem same_tag {r : ∀ i, (f i).E → (f i).E → Prop} {i j : Union.E f}
    (h : Union.Same f r i j) : i.1 = j.1 := by
  cases h
  rfl

/-- Arbitrary causes and read sources do not create cross-component
Links when PO and synchronization scope retain the two tags. -/
theorem link_tag {X : Execution (Union.E f) Nat} {i j : Union.E f}
    (h : Direct.Link (Union.p f) X i j) : i.1 = j.1 := by
  induction h with
  | localOrder po => exact same_tag f po
  | synchronize l _ _ _ _ sc r =>
    exact (same_tag f l).trans ((same_tag f sc).trans (same_tag f r))
  | trans _ _ left right => exact left.trans right
end Tags

theorem no_link (g a : Graph) (X : Execution (Collate.graph g a).E Nat)
    (i : a.E) (j : g.E) :
    ¬ Direct.Link (Collate.graph g a).p X (Collate.cells g a i) (Collate.device g a j) :=
  fun h => Bool.false_ne_true (link_tag (Collate.pair g a) h).symm

theorem no_cause (g a : Graph) (i : a.E) (j : g.E) :
    ¬ (Collate.graph g a).x.cause (Collate.cells g a i) (Collate.device g a j) := by
  rintro (lt|same)
  · exact Nat.lt_irrefl 0 lt
  · cases same

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (p : Boundary g) (z : DeviceView v n u g)
    (a : Graph) (m : ∀ d, Direct.Map v d n a.E a.A)

theorem separated :
    Need (Collate.view a z) (Collate.maps g a m)
      (fun i j => ¬ (Collate.graph g a).x.cause i j) := by
  intro d x t f _
  unfold Stack.output
  rw [Collate.map]
  exact no_cause g a ((m d).read x t) ((Stack.output z d).writer x (.output f))

/-- For any C event, crossing into B is equivalent to the target
having side 2. No value, timestamp, RF or Q1 success appears here. -/
theorem crossing (i : a.E) (j : g.E) :
    (p.woven a).x.cause (Collate.cells g a i) (Collate.device g a j) ↔ p.side j = 2 := by
  constructor
  · rintro (prev|lt)
    · exact False.elim (no_cause g a i j prev)
    · change 1 < p.side j at lt
      rcases p.bound j with lo|hi
      · omega
      · exact hi
  · intro hi
    exact .inr (show 1 < p.side j by omega)

def Late := ∀ d, ∀ x : Direct.Row v d n, ∀ f,
  p.side ((Stack.output z d).writer x (.output f)) = 2

theorem operand (f : F) : ∃ t, Overlay.Uses t f := by
  cases f with
  | x b => exact ⟨.tile b,rfl⟩
  | domain => exact ⟨.slot (.domain 0),rfl⟩
  | mask => exact ⟨.slot (.mask 0),rfl⟩
  | idx k => exact ⟨.slot (.idx k),rfl⟩
  | weight k => exact ⟨.slot (.weight k),Or.inr rfl⟩

theorem to_emit {d} (x : Direct.Row v d n) (f : F) (i : a.E) :
    (p.woven a).x.cause (Collate.cells g a i)
      ((Stack.output (p.inserted a z) d).writer x (.output f)) ↔
      p.side ((Stack.output z d).writer x (.output f)) = 2 := by
  rw [p.output a z d]
  exact crossing p a i ((Stack.output z d).writer x (.output f))

theorem before_iff_late :
    Overlay.Before (p.inserted a z) (Collate.maps g a m) ↔ Late p z := by
  constructor
  · intro h d x f
    obtain ⟨t,used⟩ := operand f
    exact (to_emit p z a x f ((m d).read x t)).mp (h d x t f used)
  · intro late d x t f _
    exact (to_emit p z a x f ((m d).read x t)).mpr (late d x f)

theorem via_iff_late :
    Relayable (p.inserted a z) (Collate.maps g a m) ↔ Late p z :=
  ⟨fun h d x f => (to_emit p z a x f ((m d).writer x (.output f))).mp (h d x f),
   fun h d x f => (to_emit p z a x f ((m d).writer x (.output f))).mpr (h d x f)⟩

theorem woven_unlinked :
    Need (p.inserted a z) (Collate.maps g a m)
      (fun i j => ¬ Direct.Link (p.woven a).p (p.woven a).x i j) := by
  intro d x t f _
  rw [p.output a z d]
  exact no_link g a (p.woven a).x ((m d).read x t)
    ((Stack.output z d).writer x (.output f))

/-- The original B side is entirely below the inserted C level.
This is another consistent model of the same original two components. -/
def reverseGap (g : Graph) : Boundary g where
  side _ := 0
  bound _ := Or.inl rfl
  rises _ := Nat.le_refl _
  full h := False.elim (Nat.lt_irrefl 0 h)

theorem reversed :
    let e := ((reverseGap g).woven a).x
    Need ((reverseGap g).inserted a z) (Collate.maps g a m)
      (fun i j => e.cause j i ∧ ¬ e.cause i j) := by
  dsimp only
  intro d x t f _
  constructor
  · rw [(reverseGap g).output a z d]
    exact .inr (show 0 < 1 by decide)
  · intro h
    have bad : (0 : Nat) = 2 :=
      (to_emit (reverseGap g) z a x f ((m d).read x t)).mp h
    cases bad

#assert_proof_axioms same_tag
#assert_proof_axioms link_tag
#assert_proof_axioms no_link
#assert_proof_axioms no_cause
#assert_proof_axioms separated
#assert_proof_axioms crossing
#assert_proof_axioms operand
#assert_proof_axioms to_emit
#assert_proof_axioms before_iff_late
#assert_proof_axioms via_iff_late
#assert_proof_axioms woven_unlinked
#assert_proof_axioms reverseGap
#assert_proof_axioms reversed
#print axioms before_iff_late
#print axioms woven_unlinked
#print axioms reversed
end Q1.Progress.Output.Dispatch.W2PO
