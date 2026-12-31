import DPublicSource

/-! Per-operand conditions for replacing only C's output by B's emit.
The graph is fixed *before* choosing the extra program order. No completed
future, output equality, selected RF or target provider is assumed in the
causality test. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.DeepEP.Normal CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Exhaustive over value operands. The independent access obligations
for all metadata lanes are still present in the underlying C provider. -/
structure Six (r : Direct.Stage → F → Prop) : Prop where
  hidden : ∀ b, r (.tile b) (.x b)
  domain : r (.slot (.domain 0)) .domain
  mask : r (.slot (.mask 0)) .mask
  index : ∀ k, r (.slot (.idx k)) (.idx k)
  gate : ∀ k, r (.slot (.idx k)) (.weight k)
  weight : ∀ k, r (.slot (.weight k)) (.weight k)

theorem six_iff (r : Direct.Stage → F → Prop) :
    (∀ t f, Overlay.Uses t f → r t f) ↔ Six r := by
  constructor
  · intro h
    exact ⟨fun b => h (.tile b) (.x b) rfl,
      h (.slot (.domain 0)) .domain rfl,
      h (.slot (.mask 0)) .mask rfl,
      fun k => h (.slot (.idx k)) (.idx k) rfl,
      fun k => h (.slot (.idx k)) (.weight k) (Or.inl rfl),
      fun k => h (.slot (.weight k)) (.weight k) (Or.inr rfl)⟩
  intro h t f used
  cases t with
  | rdma _ => exact False.elim used
  | output _ => exact False.elim used
  | tile b =>
    change f = .x b at used
    subst f
    exact h.hidden b
  | slot t =>
    cases f with
    | x _ => exact False.elim used
    | domain =>
      change t = .domain 0 at used
      subst t
      exact h.domain
    | mask =>
      change t = .mask 0 at used
      subst t
      exact h.mask
    | idx k =>
      change t = .idx k at used
      subst t
      exact h.index k
    | weight k =>
      change t = .idx k ∨ t = .weight k at used
      rcases used with rfl|rfl
      · exact h.gate k
      · exact h.weight k

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {g : Graph} (z : DeviceView v n u g)
    (m : ∀ d, Direct.Map v d n g.E g.A)

def Need (R : g.E → g.E → Prop) :=
  ∀ d, ∀ x : Direct.Row v d n, ∀ t f, Overlay.Uses t f →
    R ((m d).read x t) ((Stack.output z d).writer x (.output f))

theorem need_iff (R : g.E → g.E → Prop) :
    Need z m R ↔ ∀ d, ∀ x : Direct.Row v d n,
      Six (fun t f => R ((m d).read x t) ((Stack.output z d).writer x (.output f))) :=
  ⟨fun h d x => (six_iff _).mp (h d x),fun h d x => (six_iff _).mpr (h d x)⟩

/-- An unchecked proposal, defined even if the old X lacks an edge. -/
def proposed : Program g.E g.A Nat :=
  { g.p with programOrder := fun i j => g.p.programOrder i j ∨
      ∃ d, ∃ x : Direct.Row v d n, ∃ t f, Overlay.Uses t f ∧
        i = (m d).read x t ∧ j = (Stack.output z d).writer x (.output f) }

theorem direct : Need z m (proposed z m).programOrder :=
  fun d x t f h => .inr ⟨d,x,t,f,h,rfl,rfl⟩

/-- Least relation containing all old and all requested *direct* PO
pairs. A program using indirect Links can require fewer direct pairs. -/
theorem least (R : g.E → g.E → Prop) :
    (∀ i j, (proposed z m).programOrder i j → R i j) ↔
    (∀ i j, g.p.programOrder i j → R i j) ∧ Need z m R := by
  constructor
  · intro h
    exact ⟨fun i j po => h i j (.inl po),fun d x t f use => h _ _ (direct z m d x t f use)⟩
  rintro ⟨keep,needed⟩ i j (old|⟨d,x,t,f,used,rfl,rfl⟩)
  · exact keep i j old
  · exact needed d x t f used

/-- This is a test against a pre-existing execution, not a definition
of an execution by adding the very cause relation one wants to infer. -/
theorem valid_iff :
    Consistent (proposed z m) g.x ↔ Overlay.Before z m := by
  constructor
  · intro ok d x t f used
    exact ok.programOrderCausal (direct z m d x t f used)
  · intro before
    exact (Overlay.schedule before).consistent

theorem links_force_before {P : Program g.E g.A Nat} (ok : Consistent P g.x)
    (h : Need z m (Direct.Link P g.x)) : Overlay.Before z m :=
  fun d x t f used => (h d x t f used).cause ok

theorem some_schedule_iff :
    (∃ s : Schedule g, Need z m (Direct.Link s.program g.x)) ↔ Overlay.Before z m := by
  constructor
  · rintro ⟨s,h⟩
    exact links_force_before z m s.consistent h
  · intro before
    exact ⟨Overlay.schedule before,fun _ x t f use => Overlay.localEdge before x t f use⟩

#assert_proof_axioms six_iff
#assert_proof_axioms need_iff
#assert_proof_axioms direct
#assert_proof_axioms least
#assert_proof_axioms valid_iff
#assert_proof_axioms links_force_before
#assert_proof_axioms some_schedule_iff
#print axioms valid_iff
#print axioms some_schedule_iff
end Q1.Progress.Output.Dispatch.W2PO
