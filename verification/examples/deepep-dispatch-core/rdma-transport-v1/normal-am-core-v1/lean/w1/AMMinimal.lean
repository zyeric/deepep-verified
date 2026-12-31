import AMDirect
import AMReuseFlow

/-! Inside the logical flow graph there is a least generating relation.
Local paths cannot bypass a basis edge by leaving the address plane
and returning. The only dispensable dependency edges take X straight
to emit. The claim does not range over arbitrary chronological POs. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open EveningC.SerialCut (program prior)
open _root_.W2.Stream (Event Posting)
open Reuse (stages level dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {i j : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem orderedChain (sub : ∀ x y, R x y → flow u cold p x y) (path : Chain R i j) :
    stages sch i j := by
  induction path with
  | edge h => exact Reuse.flowStages u cold p (sub _ _ h)
  | join _ _ left right => exact Reuse.stages_trans left right

theorem localChain (sub : ∀ x y, R x y → flow u cold p x y) (path : Chain R i j)
    (same : level ((sch).addr i) = level ((sch).addr j)) :
    Chain (fun x y => R x y ∧ localOrder (program sch) x y) i j := by
  induction path with
  | edge h =>
    rcases sub _ _ h with loc | dep
    · exact .edge ⟨h,loc⟩
    exact (Nat.ne_of_lt (Reuse.climbs u cold p dep) same).elim
  | join first last left right =>
    have a := Reuse.stages_le (orderedChain u cold p sub first)
    have b := Reuse.stages_le (orderedChain u cold p sub last)
    exact .join (left (by omega)) (right (by omega))

theorem localDirect (key : basis (program sch) i j) :
    DirectOnly (flow u cold p) i j := by
  intro R sub path
  have eq : (sch).addr i = (sch).addr j := key.1.2.1
  have short := localChain u cold p sub path (congrArg level eq)
  exact (indispensable (Clocked.serial sch)
    (R := fun x y => R x y ∧ localOrder (program sch) x y)
    (fun _ _ h => h.2) key short).1

theorem essential_direct (key : essential u cold p i j) :
    DirectOnly (flow u cold p) i j := by
  rcases key.1 with loc | dep
  · exact localDirect u cold p loc
  exact direct u cold p dep key.2

theorem coversFlow (g : Generates u cold p R) (edge : flow u cold p i j) :
    Chain R i j :=
  edge.elim (generated u cold g i j) (fun d => g i j (.inr d))

theorem classification (edge : flow u cold p i j) :
    DirectOnly (flow u cold p) i j ↔ essential u cold p i j :=
  ⟨fun forced => forced _ (included u cold p) (coversFlow u cold p (generates u cold p) edge),
    essential_direct u cold p⟩

theorem minimal (sub : ∀ x y, R x y → flow u cold p x y) :
    Generates u cold p R ↔ ∀ x y, essential u cold p x y → R x y := by
  constructor
  · intro g x y key
    exact essential_direct u cold p key R sub (g x y key.1)
  exact fun inc x y e => (generates u cold p x y e).enlarge inc

theorem closure (sub : ∀ x y, R x y → flow u cold p x y) :
    (∀ x y, Chain R x y ↔ Chain (flow u cold p) x y) ↔
    ∀ x y, essential u cold p x y → R x y := by
  rw [← minimal u cold p sub]
  constructor
  · exact fun eq x y h => (eq x y).mpr (.edge (linksFlow u cold p x y h))
  intro g x y
  refine ⟨fun path => path.enlarge sub,?_⟩
  intro path
  induction path with
  | edge h => exact coversFlow u cold p g h
  | join _ _ left right => exact .join left right

theorem delete_iff (sub : ∀ x y, R x y → flow u cold p x y) (g : Generates u cold p R)
    (a b : Event p) :
    Generates u cold p (dropPair R a b) ↔ ¬ essential u cold p a b := by
  rw [minimal u cold p (R := dropPair R a b) (fun x y h => sub x y h.1)]
  constructor
  · exact fun inc key => (inc a b key).2 rfl rfl
  intro skip x y key
  refine ⟨(minimal u cold p sub).mp g x y key,?_⟩
  intro ea eb
  subst x y
  exact skip key

#assert_proof_axioms orderedChain
#assert_proof_axioms localChain
#assert_proof_axioms localDirect
#assert_proof_axioms essential_direct
#assert_proof_axioms coversFlow
#assert_proof_axioms classification
#assert_proof_axioms minimal
#assert_proof_axioms closure
#assert_proof_axioms delete_iff
#print axioms minimal
#print axioms classification
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
