import MNSourceNative
import MNVoteExact

/-! Finite safety on the actual choice clock. No completion time or
event graph needs to be supplied. Both environmental conditions are
formulated without the post-state monitor or a successful suffix. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}

def ReadInputs (v : Pair.Trace B) (n : Nat) := Writes.Prior v n ∧ Ballot.Covered v n

theorem provide_iff (cold : v.state 0 = Pair.initial B) :
    ReadInputs v n ↔ Provider v n := by
  rw [← prefixLegal_iff cold n,ReadInputs,Writes.prior_iff cold,← prefixNoJump_iff_interior cold,
    ← Ballot.prefixNoVote_iff_covered cold]
  constructor
  · rintro ⟨source,vote⟩ i hi (⟨c,w,l,x,j,h⟩ | ⟨c,d,h⟩)
    · exact source i hi c w l x j h
    exact vote i hi c d h
  exact fun ok =>
    ⟨fun i hi c w l x j h => ok i hi (.inl ⟨c,w,l,x,j,h⟩),
     fun i hi c d h => ok i hi (.inr ⟨c,d,h⟩)⟩

theorem reads_iff (cold : v.state 0 = Pair.initial B) :
    ReadsLegal v ↔ ∀ n, ReadInputs v n :=
  (prefixes_iff cold).trans (forall_congr' fun _ => (provide_iff cold).symm)

theorem readsOfOwnerAgreement (cold : v.state 0 = Pair.initial B)
    (stores : ∀ n, Writes.Prior v n) (votes : ScanOwnerAgreement v) : ReadsLegal v :=
  (reads_iff cold).mpr fun n => ⟨stores n,Ballot.coverOfAgreement cold votes n⟩

theorem readsOfWindow (cold : v.state 0 = Pair.initial B)
    (stores : ∀ n, Writes.Prior v n) (votes : ScanVoteWindow v) : ReadsLegal v :=
  readsOfOwnerAgreement cold stores (ownerAgreementOfCoherence (coherenceOfEpoch (epochOfWindow votes)))

#assert_proof_axioms provide_iff
#assert_proof_axioms reads_iff
#assert_proof_axioms readsOfOwnerAgreement
#assert_proof_axioms readsOfWindow
#print axioms reads_iff

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
