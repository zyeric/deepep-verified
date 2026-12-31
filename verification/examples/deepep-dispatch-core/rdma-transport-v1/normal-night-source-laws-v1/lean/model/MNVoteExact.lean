import MNVoteRecord

/-! A final-row probe is safe exactly when every lane's request
for a head in this scan is matched by one request by each active
owner. The rows need not agree. No service or read-source hypothesis. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Ballot
open N9.CoordinatorWindow.Projected (activeLane)
open Viability (Aligned blank phase)
open CreditBridge (board)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {a : Input} {u : Run a}
  {r : R} {d : D} {l : L} {n i : Nat}

def Cover (u : Run a) (d : D) (n : Nat) :=
  ∀ l, Recorded u d n l → ∀ s : S, Recorded u d n (activeLane s)

def Covered (v : Pair.Trace B) (n : Nat) :=
  ∀ i, i < n → ∀ c d, RetirementProbe (v.channel c) d i 7 → Cover (v.channel c) d (i+1)

theorem cover_iff_aligned (cold : u.state 0 = World.initial a) :
    Cover u d n ↔ Aligned (board u d n) := by
  constructor
  · intro ok s empty l
    exact (blank_iff_unrecorded cold d n l).mpr fun hit =>
      (blank_iff_unrecorded cold d n _).mp empty (ok l hit s)
  · intro ok l hit s
    apply Classical.byContradiction
    exact fun no => (blank_iff_unrecorded cold d n _).mp
      (ok s ((blank_iff_unrecorded cold d n _).mpr no) l) hit

theorem lastProbe_iff :
    RetirementProbe u d i 7 ↔
      u.site i = .scan d ∧ phase (board u d i) = 14 ∧ phase (board u d (i+1)) = 15 := by
  constructor
  · rintro ⟨site,live,off,row⟩
    have before : phase (board u d i) = 14 := by
      change phase ((u.state i).scan d) = 14
      simp [phase,off,row]
      decide
    refine ⟨site,before,?_⟩
    have room : ((u.state i).scan d).cursor < 8 := by rw [row]; decide
    unfold board at before ⊢
    rw [Extra.scanStep d i site,(Viability.phase_next live room _ _).1,before]
  · rintro ⟨site,before,after⟩
    have live : ((u.state i).scan d).exited = false := by
      cases eq : ((u.state i).scan d).exited with
      | false => rfl
      | true =>
        unfold board at before after
        rw [Extra.scanStep d i site] at after
        simp [Scanner.tick,eq,before] at after
    have atRow := Viability.phase_here (r := 7) before
    exact ⟨site,live,atRow.2,atRow.1⟩

theorem vote_iff_cover {c : D} (cold : v.state 0 = Pair.initial B) :
    ¬ LastVote v i c d ↔
      (RetirementProbe (v.channel c) d i 7 → Cover (v.channel c) d (i+1)) := by
  rw [lastVote_iff,lastProbe_iff,cover_iff_aligned (Native.coldChannel v cold c),
    Viability.aligned_iff]
  constructor
  · intro ok probe
    exact Classical.byContradiction fun bad => ok ⟨probe.1,probe.2.1,probe.2.2,bad⟩
  rintro ok ⟨a,b,e,bad⟩
  exact bad (ok ⟨a,b,e⟩)

theorem prefixNoVote_iff_covered (cold : v.state 0 = Pair.initial B) :
    (∀ i, i < n → ∀ c d, ¬ LastVote v i c d) ↔ Covered v n :=
  ⟨fun ok i lt c d => (vote_iff_cover cold).mp (ok i lt c d),
   fun ok i lt c d => (vote_iff_cover cold).mpr (ok i lt c d)⟩

theorem p8_iff_covered (cold : v.state 0 = Pair.initial B) :
    (∀ i c d, ¬ LastVote v i c d) ↔ ∀ n, Covered v n :=
  ⟨fun ok _ => (prefixNoVote_iff_covered cold).mp (fun i _ => ok i),
   fun ok i => (prefixNoVote_iff_covered cold).mpr (ok (i+1)) i (Nat.lt_succ_self _)⟩

theorem coverOfAgreement (cold : v.state 0 = Pair.initial B) (ok : ScanOwnerAgreement v) :
    ∀ n, Covered v n :=
  (p8_iff_covered cold).mp (noLastVoteOfOwnerAgreement cold ok)

#assert_proof_axioms cover_iff_aligned
#assert_proof_axioms lastProbe_iff
#assert_proof_axioms vote_iff_cover
#assert_proof_axioms prefixNoVote_iff_covered
#assert_proof_axioms p8_iff_covered
#assert_proof_axioms coverOfAgreement
#print axioms p8_iff_covered

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Ballot
