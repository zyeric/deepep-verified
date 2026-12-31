import O1Core
import CreditCongruence

/-! Key and row comparison between a given final pair history and a
given Safe.Plan. This alone makes no claim about merged queue positions. -/
namespace Q1.Progress.Output.Bridge
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n : Nat}
  {a : Safe.Plan}

abbrev Index (v : Pair.Trace B) (d : D) (r : R) (n : Nat) :=
  { e : Item // Actual v d r n e }

def layout (h : Result v d r n) : Safe.Credit.Layout (Index v d r n) where
  size := (keys B d r).length
  key i := i.val.key B
  row i := i.val.row B d r
  range k := by
    constructor
    · intro lt
      obtain ⟨e,x,eq,_⟩ := (h.rows k).mp lt
      exact ⟨⟨e,x⟩,eq⟩
    · rintro ⟨i,rfl⟩
      exact i.property.address
  unique i j he := Subtype.ext (i.property.byKey j.property he)
  ordered i j he := i.property.ordered j.property he

def Selects (B : Launch) (d : D) (a : Safe.Plan) (r : R) :=
  ∀ s t, wants B d r s t ↔ a.wants r s t

variable (h : Result v d r n) (same : Selects B d a r)
include same

theorem toPlan (h : Result v d r n) : (layout h).embeds (Safe.Credit.layout a r) := by
  intro i
  obtain ⟨j,key,_⟩ := (a.once r _ _).mp ((same _ _).mp i.property.eligible)
  exact ⟨j,key⟩

theorem fromPlan (h : Result v d r n) : (Safe.Credit.layout a r).embeds (layout h) := by
  intro j
  obtain ⟨e,hx,key,_⟩ := (h.delivery _ _).mp ((same _ _).mpr (a.origin j).1)
  exact ⟨⟨e,hx⟩,key⟩

include h
theorem size : (keys B d r).length = a.size r :=
  Nat.le_antisymm (Safe.Credit.Layout.fits (toPlan same h))
    (Safe.Credit.Layout.fits (fromPlan same h))

theorem sameRow {e : Item} (x : Actual v d r n e) (j : a.Event r)
    (key : e.key B = a.key j) : e.row B d r = a.row j :=
  Nat.le_antisymm (Safe.Credit.Layout.lower (toPlan same h) ⟨e,x⟩ j key)
    (Safe.Credit.Layout.lower (fromPlan same h) j ⟨e,x⟩ key.symm)

#assert_proof_axioms size
#assert_proof_axioms sameRow
end Q1.Progress.Output.Bridge
