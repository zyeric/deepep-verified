import LWChoices
import MNVoteExact
import NWPosting

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
open CommVerify.EventGraph (Execution)
open N9.CoordinatorWindow.Projected (activeLane)
open Viability (blank)
open CreditBridge (board)

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

/-- Only the final retirement probe of an already retired reader can need
coordination. If any lane has requested a head or now offers zero, only
owners still missing a request must offer zero. Use the pre-state and
current raw samples. No choice from a later step is consulted. -/
def MissingOffer {a : Input} (u : Run a) (d : D) (i : Nat) : Prop :=
  RetirementProbe u d i 7 →
  ((u.state i).ports d 7).retired = true →
  (∃ l : L, blank (board u d i) l ≠ true ∨ (u.offer i).sample l = some 0) →
  ∀ s : S, blank (board u d i) (activeLane s) = true →
    (u.offer i).sample (activeLane s) = some 0

/-- The obligation on the raw sample is exact at a final probe. -/
theorem missing_iff_cover {a : Input} {u : Run a} {d : D} {i : Nat}
    (cold : u.state 0 = World.initial a) :
    MissingOffer u d i ↔ (RetirementProbe u d i 7 → Ballot.Cover u d (i+1)) := by
  have zero (p : RetirementProbe u d i 7) (ret : ((u.state i).ports d 7).retired = true)
      (l : L) : Ballot.ZeroAt u d i l ↔ (u.offer i).sample l = some 0 := by
    constructor
    · rintro ⟨r,q,hit⟩
      have eq : r = 7 := Fin.ext (q.2.2.2.symm.trans p.2.2.2)
      subst r
      exact hit.resolve_left (fun live => Bool.noConfusion (ret.symm.trans live))
    exact fun h => ⟨7,p,.inr h⟩
  have before (p : RetirementProbe u d i 7) (l : L)
      (h : blank (board u d (i+1)) l = true) :
      ¬ Ballot.ZeroAt u d i l ∧ blank (board u d i) l = true := by
    have was := (Ballot.blankStep cold d i l).mp h
    have room : (board u d i).cursor < 8 :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq p.2.2.2) (7 : R).isLt
    exact ⟨was.1,was.2.resolve_right (fun done => Nat.not_le_of_lt room done.2.2)⟩
  constructor
  · intro feed p
    apply (Ballot.cover_iff_aligned cold).mpr
    intro s miss l
    obtain ⟨no,old⟩ := before p _ miss
    have ret := ((Ballot.probe_skip p _).mp no).2
    have reject (h : blank (board u d i) l ≠ true ∨ (u.offer i).sample l = some 0) : False :=
      no ((zero p ret _).mpr (feed p ret ⟨l,h⟩ s old))
    exact (Ballot.blankStep cold d i l).mpr
      ⟨fun h => reject (.inr ((zero p ret l).mp h)),
       .inl (Classical.byContradiction fun h => reject (.inl h))⟩
  rintro cover p ret ⟨l,h⟩ s old
  apply Classical.byContradiction
  intro no
  have miss := (Ballot.blankStep cold d i (activeLane s)).mpr
    ⟨fun hit => no ((zero p ret _).mp hit),.inl old⟩
  have was := before p l ((Ballot.cover_iff_aligned cold).mp (cover p) s miss l)
  exact h.elim (fun a => a was.2) (fun b => was.1 ((zero p ret _).mpr b))

/-- The existing stream discharges history for the same finite prefix.
The remaining obligation is pointwise on the last row of that scan. -/
theorem prefix_iff_missing {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X) (n : Nat) :
    (Q1.Progress.Evening.Monitor.AllWords.run B (Native.tape v.offer n)).strict = none ↔
      ∀ i, i < n → ∀ c d, MissingOffer (v.channel c) d i := by
  have step (i : Nat) (c d : D) :
      MissingOffer (v.channel c) d i ↔ ¬ LastVote v i c d :=
    (missing_iff_cover (Native.coldChannel v cold c)).trans (Ballot.vote_iff_cover cold).symm
  refine (Q1.Progress.Evening.Monitor.AllWords.full_pass cold n).trans ?_
  constructor
  · intro good i lt c d
    exact (step i c d).mpr (fun bad => (good i lt c).2 d (lastVote_iff.mp bad))
  intro feed i lt c
  exact ⟨log.history n c i lt,fun d bad => (step i c d).mp (feed i lt c d) (lastVote_iff.mpr bad)⟩

theorem accepted_iff_missing {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X) :
    Accepted B v.offer ↔ ∀ c d i, MissingOffer (v.channel c) d i := by
  constructor
  · intro ok c d i
    exact (prefix_iff_missing cold log (i+1)).mp (ok _) i (Nat.lt_succ_self _) c d
  intro feed n
  exact (prefix_iff_missing cold log n).mpr (fun i _ c d => feed c d i)

/-- A sufficient policy may supply both owners together when either is missing. -/
def LastPairOffer {a : Input} (u : Run a) (d : D) (i : Nat) : Prop :=
  RetirementProbe u d i 7 →
  ((u.state i).ports d 7).retired = true →
  (∃ s : S, blank (board u d i) (activeLane s) = true) →
  (∃ l : L, blank (board u d i) l ≠ true ∨ (u.offer i).sample l = some 0) →
  ∀ s : S, (u.offer i).sample (activeLane s) = some 0

theorem pairToMissing {a : Input} {u : Run a} {d : D} {i : Nat}
    (feed : LastPairOffer u d i) : MissingOffer u d i :=
  fun p ret fired s old => feed p ret ⟨s,old⟩ fired s

theorem acceptedFromPair {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat}
    (cold : v.state 0 = Pair.initial B) (log : Poll.Stream v X)
    (feed : ∀ c d i, LastPairOffer (v.channel c) d i) : Accepted B v.offer :=
  (accepted_iff_missing cold log).mpr fun c d i => pairToMissing (feed c d i)

#assert_proof_axioms missing_iff_cover
#assert_proof_axioms prefix_iff_missing
#assert_proof_axioms accepted_iff_missing
#assert_proof_axioms acceptedFromPair
#print axioms accepted_iff_missing
#print axioms acceptedFromPair

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight
