import ParamProgram
import ODByteView

/-! Each field equation is about the first byte of a word. This
does not assert that two allocations are physically disjoint. -/
namespace Q1.OccurrenceDelivery.SourceCall.FieldAddress
open CommVerify.DeepEP.Normal (F XWord)
open ByteView (Address idxAt wtAt srcAt maskAt)

structure Chart (cell : Dest → Nat → F → Address) : Prop where
  hidden : ∀ z j (w : XWord), cell z j (.x w) = ⟨z,.hidden,1536*j + 4*w.val⟩
  source : ∀ z j, cell z j .domain = srcAt z j
  mask : ∀ z j, cell z j .mask = maskAt z j
  index : ∀ z j i, cell z j (.idx i) = idxAt z j i
  weight : ∀ z j i, cell z j (.weight i) = wtAt z j i

set_option maxHeartbeats 3000000
variable {cell : Dest → Nat → F → Address}

theorem destination (law : Chart cell) (z : Dest) (j : Nat) (f : F) :
    (cell z j f).dst = z := by
  cases f
  · rw [law.hidden]
  · rw [law.source]; rfl
  · rw [law.mask]; rfl
  · rw [law.index]; rfl
  · rw [law.weight]; rfl

theorem injective (law : Chart cell) {z z' : Dest} {j j' : Nat} {f b : F} :
    cell z j f = cell z' j' b ↔ z = z' ∧ j = j' ∧ f = b := by
  constructor
  · intro eq
    have zz := congrArg Address.dst eq
    rw [destination law,destination law] at zz
    subst z'
    refine ⟨rfl,?_⟩
    cases f <;> cases b <;>
      simp [law.hidden,law.source,law.mask,law.index,law.weight,srcAt,maskAt,idxAt,wtAt,
        ← Fin.val_inj] at eq ⊢ <;> omega
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

#assert_proof_axioms destination
#assert_proof_axioms injective
#print axioms injective
end Q1.OccurrenceDelivery.SourceCall.FieldAddress
