import ODRows
import ODContiguous
import ODDelivery
import ODWords

/-! A completed Q1 observation gives delivery under input-side routing
    obligations. This theorem alone does not select a completed trace. -/
namespace Q1.OccurrenceDelivery.Model
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Q1.Progress.Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v m} {done : v.Finished m}

/-- Coverage and disjointness are required only for occupied expert IDs. -/
def UniqueOwners (b : Batch) (l : Layout) : Prop :=
  ∀ p, InBatch b p → ∀ k, b.idx p k ≠ invalid →
    ∃ z, Owns l z (b.idx p k) ∧ ∀ y, Owns l y (b.idx p k) → y = z

theorem inputRouting (small : Fits (layout u)) (part : UniqueOwners (batch u) (layout u)) :
    Routing (batch u) (layout u) :=
  routing (legal u) small part

/-- A contiguous layout with an in-range bound suffices. In particular
    width zero is permitted when there are no valid occurrences. -/
theorem uniformInputs {w : Nat} (eq : layout u = uniformLayout w)
    (size : w * 16 < 2147483648)
    (range : ∀ p, InBatch (batch u) p → ∀ k, (batch u).idx p k ≠ invalid →
      (batch u).idx p k < w * 16) :
    Fits (layout u) ∧ UniqueOwners (batch u) (layout u) := by
  rw [eq]
  exact ⟨uniformFits_iff.mpr size,fun p hp k hk => uniformPartition (range p hp k hk)⟩

theorem cut (z : Entrance.Supplied u fit h done) (mask : u.Routed)
    (small : Fits (layout u)) (part : UniqueOwners (batch u) (layout u)) :
    Delivery (batch u) (layout u) (actualRows z) :=
  deliver (inputRouting small part) (rowsOK z (Late.output z) mask small)

theorem uniformCut (z : Entrance.Supplied u fit h done) (mask : u.Routed)
    {w : Nat} (eq : layout u = uniformLayout w)
    (size : w * 16 < 2147483648)
    (range : ∀ p, InBatch (batch u) p → ∀ k, (batch u).idx p k ≠ invalid →
      (batch u).idx p k < w * 16) :
    Delivery (batch u) (layout u) (actualRows z) := by
  obtain ⟨small,part⟩ := uniformInputs eq size range
  exact cut z mask small part

/-- On the same receive list, converting via 32 unsigned bits is the
    identity, including repeated and zero-valued observations. -/
theorem rawAtCut (z : Entrance.Supplied u fit h done) (mask : u.Routed)
    (small : Fits (layout u)) (part : UniqueOwners (batch u) (layout u)) :
    (validReceived (actualRows z)).map (fun w => ((weightWord w.weightBits).toNat : Int)) =
      (validReceived (actualRows z)).map (fun w => (w.weightBits : Int)) :=
  (cut z mask small part).rawWeights (inputRouting small part)

#assert_proof_axioms inputRouting
#assert_proof_axioms uniformInputs
#assert_proof_axioms cut
#assert_proof_axioms uniformCut
#assert_proof_axioms rawAtCut
end
end Q1.OccurrenceDelivery.Model
