import AMFinal

/-! The retained matches preserve the actual basis and the selected
operand edges in both directions. A nonempty chain ending in the
prefix stays inside it, including all its intermediate vertices. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Cross (Match SamePrefix)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
local notation "maskP" => _root_.W2.Mask.program

variable {B : Launch} {v w : Pair.Trace B} {n k : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event p} {i' j' : Event q}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes init q

theorem basisAcross (data : SamePrefix u cold init n X Y)
    (a : Match u cold init n i i') (b : Match u cold init n j j') :
    basis (program old) i j ↔ basis (program new) i' j' := by
  constructor
  · rintro ⟨loc,none⟩
    refine ⟨(a.order b).mp loc,?_⟩
    rintro ⟨r,lft,rgt⟩
    obtain ⟨x,pair⟩ := data.backward r (Deps.cutClosed u init q n r j' (.inl rgt) b.right)
    exact none ⟨x,(a.order pair).mpr lft,(pair.order b).mpr rgt⟩
  rintro ⟨loc,none⟩
  refine ⟨(a.order b).mpr loc,?_⟩
  rintro ⟨r,lft,rgt⟩
  obtain ⟨x,pair⟩ := data.forward r (Deps.cutClosed u cold p n r j (.inl rgt) b.left)
  exact none ⟨x,(a.order pair).mp lft,(pair.order b).mp rgt⟩

theorem stepsAcross (data : SamePrefix u cold init n X Y)
    (a : Match u cold init n i i') (b : Match u cold init n j j') :
    steps u cold p i j ↔ steps u init q i' j' :=
  or_congr (basisAcross data a b) (edgeAcross data a b)

theorem chainAlong
    (entries : ∀ x, byCut old n x → ∃ y : Event q, Match u cold init n x y)
    (step : ∀ x y r s, Match u cold init n x r → Match u cold init n y s →
      steps u cold p x y → steps u init q r s)
    (a : Match u cold init n i i') (b : Match u cold init n j j')
    (path : Chain (steps u cold p) i j) : Chain (steps u init q) i' j' := by
  induction path generalizing i' j' with
  | edge e => exact .edge (step _ _ _ _ a b e)
  | join _ last lft rgt =>
    obtain ⟨_,pair⟩ := entries _ (sliceChain u cold p last b.left).1
    exact .join (lft a pair) (rgt pair b)

theorem chainAcross (data : SamePrefix u cold init n X Y)
    (a : Match u cold init n i i') (b : Match u cold init n j j') :
    Chain (steps u cold p) i j ↔ Chain (steps u init q) i' j' := by
  constructor
  · exact chainAlong data.forward (fun _ _ _ _ x y => (stepsAcross data x y).mp) a b
  refine chainAlong ?_ (fun _ _ _ _ x y => (stepsAcross data x.swap y.swap).mpr) a.swap b.swap
  intro y top
  obtain ⟨x,pair⟩ := data.backward y top
  exact ⟨x,pair.swap⟩

theorem forcedAcross (data : SamePrefix u cold init n X Y)
    (a : Match u cold init n i i') (b : Match u cold init n j j') (top : byCut old k j) :
    Forced p (maskP (ordered (program old) (steps u cold p)) (byCut old k)) i j ↔
      Forced q (maskP (ordered (program new) (steps u init q)) (byCut new k)) i' j' :=
  (cutCause u cold p top).trans ((chainAcross data a b).trans
    (cutCause u init q ((b.stamp k).mp top)).symm)

#assert_proof_axioms basisAcross
#assert_proof_axioms stepsAcross
#assert_proof_axioms chainAlong
#assert_proof_axioms chainAcross
#assert_proof_axioms forcedAcross
#print axioms forcedAcross
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
