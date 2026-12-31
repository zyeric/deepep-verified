import ODIssuedCover
import ODLastOffer

/-! Keep the caller's trace and event graph. Stream accounts for the
other read-history obligations. The grant test only covers the final
row of a live scan. It uses neither a generated trace nor recurrence. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
open Q1.OccurrenceDelivery.SourceCall.Retry
open Q1.Progress.Evening (AtRead)
open Viability (phase blank)
open N9.CoordinatorWindow.Projected (activeLane)
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 5100000

variable {B : Launch} {v : Pair.Trace B} {g : Crew.Dispatch} {c d : D} {i j : Nat}
    {l : L} {r : R} {X : Execution Pulse.Node Nat}


theorem nativeIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g) :
    Probe v g c d i r ↔ RetirementProbe (v.channel c) d i r := by
  rw [probeIff cold f]
  exact ⟨fun p => ⟨p.1,probe_of_row p.2⟩,
    fun p => ⟨p.1,row_of_probe p.2.1 p.2.2.1 p.2.2.2⟩⟩

theorem missingIffRaw (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g) :
    MissingOffer (v.channel c) d i ↔ (Probe v g c d i 7 → Match g (Raw v) c d i) := by
  have init := Native.coldChannel v cold c
  rw [missing_iff_cover init,←nativeIff cold f,Ballot.cover_iff_aligned init]
  exact ⟨fun h p => (alignedRaw cold f p).mpr (h p),fun h p => (alignedRaw cold f p).mp (h p)⟩

theorem missingIffLow (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) :
    MissingOffer (v.channel c) d i ↔ (Probe v g c d i 7 → Match g (Low X) c d i) := by
  have init := Native.coldChannel v cold c
  rw [missing_iff_cover init,←nativeIff cold f,Ballot.cover_iff_aligned init]
  exact ⟨fun h p => (alignedLog cold f log p).mpr (h p),
    fun h p => (alignedLog cold f log p).mp (h p)⟩

theorem prefixIff (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) (n : Nat) :
    (Q1.Progress.Evening.Monitor.AllWords.run B (Native.tape v.offer n)).strict = none ↔
      ∀ i, i < n → ∀ c d, Probe v g c d i 7 → Match g (Low X) c d i := by
  rw [prefix_iff_missing cold log n]
  exact ⟨fun ok i lt c d => (missingIffLow cold f log).mp (ok i lt c d),
    fun ok i lt c d => (missingIffLow cold f log).mpr (ok i lt c d)⟩

theorem acceptedIffRaw (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) :
    Accepted B v.offer ↔ Guarded v g (Raw v) := by
  rw [accepted_iff_missing cold log]
  exact ⟨fun h c d i => (missingIffRaw cold f).mp (h c d i),
    fun h c d i => (missingIffRaw cold f).mpr (h c d i)⟩

theorem acceptedIffLow (cold : v.state 0 = Pair.initial B) (f : Crew.Follows v g)
    (log : Poll.Stream v X) :
    Accepted B v.offer ↔ Guarded v g (Low X) := by
  rw [accepted_iff_missing cold log]
  exact ⟨fun h c d i => (missingIffLow cold f log).mp (h c d i),
    fun h c d i => (missingIffLow cold f log).mpr (h c d i)⟩

#assert_proof_axioms nativeIff
#assert_proof_axioms missingIffRaw
#assert_proof_axioms missingIffLow
#assert_proof_axioms prefixIff
#assert_proof_axioms acceptedIffRaw
#assert_proof_axioms acceptedIffLow
#print axioms missingIffRaw
#print axioms acceptedIffLow
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine.Sweep.Issued
