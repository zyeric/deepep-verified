import DAnswers
import DEqualCut

/-! Agreement across two completed cuts of a fixed trace. Even the
original time of the publication identified by a receiver batch is
invariant. The host events can be distinct, with equal returned values.
The statement cannot compare the two traces of the negative customer. -/
namespace Q1.Progress.Output.Dispatch.CompletedCuts
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
variable {B : Launch} {v : Pair.Trace B} {n m : Nat} {d : D} {r : R} {e : Item}
    {p q : Clocks} {i j s t : Nat}

theorem releases (ready : Q1.Progress.Evening.Provider v n)
    (x : Release v n d r e p s i) (y : Release v m d r e q t j) :
    p = q ∧ s = t ∧ i = j := by
  have equal := x.line.unique y.line
  subst q
  obtain ⟨k,_,unique,_⟩ := ready.words.lookup x.bounds.2.2 x.asks
  exact ⟨rfl,x.exactValue.symm.trans y.exactValue,
    Nat.succ.inj ((unique (i+1) x.birth).trans (unique (j+1) y.birth).symm)⟩

variable {u : DLayout.SharedInput B}
    {g h : Graph} {z : DeviceView v n u g} {l : DeviceView v m u h}
    {o : Observers z} {a : Observers l}
    {w : ∀ d, Direct.Map v d n g.E g.A} {w' : ∀ d, Direct.Map v d m h.E h.A}
    {f p' : CellsAt v n g} {f' q' : CellsAt v m h}
    (left : EndToEnd z o w f p') (right : EndToEnd l a w' f' q')
include left right

theorem answers : Lookup.answer o = Lookup.answer a := by
  funext dst reader src token field
  by_cases yes : wants B dst reader src token
  · have u := (Lookup.answer_iff left dst reader src token field _).mpr ⟨yes,rfl⟩
    have v := (Lookup.answer_iff right dst reader src token field _).mpr ⟨yes,rfl⟩
    exact u.trans v.symm
  · exact ((Lookup.miss o _ _ _ _ _).mpr yes).trans ((Lookup.miss a _ _ _ _ _).mpr yes).symm

theorem simultaneous (d : D) (r : R) (e : Item) (x : Actual v d r n e) :
    ∃ y : Actual v d r m e,
    let a₁ : Direct.Row v d n := ⟨r,e,x⟩
    let a₂ : Direct.Row v d m := ⟨r,e,y⟩
    ∃ u₁ u₂ time birth,
      Through z o (w d) a₁ u₁ time birth (f d a₁) (p' d a₁) ∧
      Through l a (w' d) a₂ u₂ time birth (f' d a₂) (q' d a₂) ∧
      ((z.plan d).q u₁.1 r).stop u₁.2.val = ((l.plan d).q u₂.1 r).stop u₂.2.val ∧
      ∀ field, g.x.readValue (DHost.sample (o.host d) a₁ field) =
        h.x.readValue (DHost.sample (a.host d) a₂ field) := by
  obtain ⟨_,lhs⟩ := left.final.together
  obtain ⟨_,rhs⟩ := right.final.together
  have y := actual lhs.result.cut.done.complete rhs.result.cut.done.complete x
  obtain ⟨u₁,c₁,b₁,first⟩ := left.each d ⟨r,e,x⟩
  obtain ⟨u₂,c₂,b₂,second⟩ := right.each d ⟨r,e,y⟩
  obtain ⟨eq,stop,when⟩ := releases lhs.reads first.batch second.batch
  subst c₂
  subst b₂
  exact ⟨y,u₁,u₂,c₁,b₁,first,second,stop,fun k =>
    (first.row.read k).value.trans (second.row.read k).value.symm⟩

#assert_proof_axioms releases
#assert_proof_axioms answers
#assert_proof_axioms simultaneous
#print axioms simultaneous
end Q1.Progress.Output.Dispatch.CompletedCuts
