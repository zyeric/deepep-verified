import CommVerify.EventGraph
import CommVerify.ProofAudit

/-!
An optional operational contract for a physical memory view, separate from
PTX base causality. The caller supplies a serialization point per cell.
Times below are ordinal cuts in a common order, never cross-device clocks.
An earlier fill may serve a later request. What matters is the last point
at which its contents were validated against the serialization point.
-/
namespace CommVerify.ProxySnapshot
open CommVerify.EventGraph

structure Lookup where
  observed : Nat
  issued : Nat
  served : Nat
  validated : Nat
  reuse : Bool
  deriving DecidableEq, Repr

def Lookup.wellFormed (s : Lookup) : Prop :=
  s.observed ≤ s.issued ∧ s.issued ≤ s.served ∧ s.validated ≤ s.served ∧
  (s.reuse = false → s.issued ≤ s.validated)

/-- A matching import rejects old snapshots or revalidates them. Mapping
an actual fence to this contract is specific to a memory implementation. -/
def Lookup.imported (s : Lookup) : Prop :=
  ∃ f, s.observed ≤ f ∧ f < s.issued ∧ (s.reuse = true → f ≤ s.validated)

/-- A weakest uniform bound for *all* possible arrivals by the flag.
A particular arrival might be earlier and need a weaker bound. -/
theorem uniform {flag : Nat} {s : Lookup} :
    (∀ arrival, arrival ≤ flag → arrival ≤ s.validated) ↔ flag ≤ s.validated :=
  ⟨fun h => h flag (Nat.le_refl _), fun h _ a => Nat.le_trans a h⟩

theorem Lookup.sufficient {s : Lookup} (valid : s.wellFormed)
    (path : s.reuse = false ∨ s.imported) : s.observed ≤ s.validated := by
  rcases valid with ⟨a,_,_,direct⟩
  rcases path with d | ⟨_,o,_,r⟩
  · exact Nat.le_trans a (direct d)
  · cases b : s.reuse with
    | true => exact Nat.le_trans o (r b)
    | false => exact Nat.le_trans a (direct b)

/-- A read need not see a later version delivered *after* validation.
A version already delivered by validation cannot be skipped for an older one. -/
def SerialAt (x : Execution E V) (arrival : E → Nat) (r : E) (s : Lookup) : Prop :=
  ∀ z, x.coherence (x.readsFrom r) z → s.validated < arrival z

theorem excludeOlder {x : Execution E V} {arrival : E → Nat} {r w : E} {s : Lookup}
    (h : SerialAt x arrival r s) (time : arrival w ≤ s.validated) :
    ¬ x.coherence (x.readsFrom r) w := fun older =>
  Nat.not_lt_of_ge time (h w older)

/-- Separate stale-value exclusion from future-value exclusion. The
latter can follow from an operational credit model without making a weak
notification a synchronization edge in EventGraph. -/
theorem current {p : Program E A V} {x : Execution E V} (ok : Consistent p x)
    {r w : E} (rd : p.access r = .read)
    (notOld : ¬ x.coherence (x.readsFrom r) w)
    (sources : ∀ z, p.access z = .write → p.address z = p.address r →
      z = w ∨ x.coherence z w ∨ x.readsFrom r ≠ z) :
    x.readsFrom r = w ∧ x.readValue r = p.writeValue w := by
  have exactSource : x.readsFrom r = w := by
    rcases sources _ (ok.rfIsWrite rd) (ok.rfSameAddress rd) with eq | old | other
    · exact eq
    · exact False.elim (notOld old)
    · exact False.elim (other rfl)
  exact ⟨exactSource, (ok.valueAgreement rd).trans (congrArg p.writeValue exactSource)⟩

#assert_proof_axioms uniform
#assert_proof_axioms Lookup.sufficient
#assert_proof_axioms excludeOlder
#assert_proof_axioms current
end CommVerify.ProxySnapshot
