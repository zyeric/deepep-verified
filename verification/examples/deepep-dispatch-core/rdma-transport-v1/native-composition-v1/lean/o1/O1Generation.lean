import O1Order
import O1Transport

/-! Logical addresses are unbounded. Wraps only coincide modulo capacity. -/
namespace Q1.Progress.Output

def address (q : Nat) := (q%4,q/4)

theorem address_eq (q q' : Nat) : address q = address q' ↔ q = q' := by
  simp only [address,Prod.mk.injEq]
  omega

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n m : Nat}
  {e f : Item}

theorem outputAddress (x : Actual v d r n e) (y : Actual v d r m f)
    (same : e.point.channel = f.point.channel) :
    address e.point.index = address f.point.index ↔ e = f := by
  rw [address_eq]
  constructor
  · intro h
    apply x.byPoint y
    have aux : ∀ p q : Point, p.channel = q.channel → p.index = q.index → p = q := by
      rintro ⟨c,j⟩ ⟨c',j'⟩
      simp; exact And.intro
    exact aux _ _ same h
  · rintro rfl; rfl

theorem inputAddress (x : Actual v d r n e) (y : Actual v d r m f)
    (same : e.point.channel = f.point.channel) (s : e.source = f.source) :
    address e.ticket = address f.ticket ↔ e = f := by
  rw [address_eq]
  constructor
  · intro h
    apply x.byKey y
    have member := x.member
    have locate := x.locate
    rw [same,s] at member locate
    have eq := ticketUnique member y.member (locate.trans (h.trans y.locate.symm))
    rw [Item.key,Item.key,s,same,eq]
  · rintro rfl; rfl

theorem sameOutputSlot (x : Actual v d r n e) (y : Actual v d r m f)
    (same : e.point.channel = f.point.channel)
    (slot : e.point.index%4 = f.point.index%4) (diff : e ≠ f) :
    e.point.index/4 ≠ f.point.index/4 := by
  intro eq
  exact diff ((outputAddress x y same).mp (Prod.ext slot eq))

theorem sameInputSlot (x : Actual v d r n e) (y : Actual v d r m f)
    (same : e.point.channel = f.point.channel) (s : e.source = f.source)
    (slot : e.ticket%4 = f.ticket%4) (diff : e ≠ f) :
    e.ticket/4 ≠ f.ticket/4 := by
  intro eq
  exact diff ((inputAddress x y same s).mp (Prod.ext slot eq))

#assert_proof_axioms sameOutputSlot
#assert_proof_axioms sameInputSlot
end Q1.Progress.Output
