import BCombined
import BDefect

/-! A strictly weaker demand than full history refinement already fails:
match the final numerical cache of just one named warp and column. -/
namespace Q1.Progress.Native

theorem firstPossible {a : Input} {x : World} {o : Attempt} {d : D} {s : S} {t : Nat}
    (sample : Samples a x o d s t) : 4 ≤ a.ticket d s t ∧ 5 ≤ a.total d s := by
  have high := a.ticket_lt sample.route
  have low := sample.blocked
  omega

theorem noIntermediate {n : Nat} {link : ForwardCredit.Joint.Link n}
    (ok : link.Valid) (two : 2 ≤ link.chunk) {z : ForwardCredit.Joint.System n}
    {frames : List (ForwardCredit.Joint.PairFrame n)} (run : ForwardCredit.Joint.Prefix link z frames)
    (s : S) (w : W) : (z s).observed w ≠ 1 := by
  intro one
  have bound : link.chunk ≤ (z s).observed w :=
    observationGap (ok s) ((ForwardCredit.Joint.project run).2 s).reachable w (by omega)
  omega

namespace Trial
variable {c : D} {s : S} {i : Nat} {v : Pair.Trace launch}

theorem Defect.blocks (h : Defect c s v i) (j : Nat) (late : i+2 ≤ j)
    {n : Nat} {link : ForwardCredit.Joint.Link n} (ok : link.Valid) (two : 2 ≤ link.chunk)
    {z : ForwardCredit.Joint.System n} {frames : List (ForwardCredit.Joint.PairFrame n)}
    (run : ForwardCredit.Joint.Prefix link z frames) :
    (z s).observed (Input.warp 4) ≠ ((v.state j c).tx s).cache 0 (Input.warp 4) := by
  rw [(h.persistent j late).1]
  exact noIntermediate ok two run s _

theorem Defect.covered (h : Defect c s v i) :
    let key : ForwardCredit.Key := ⟨0,0,0,c,s,0⟩
    let u := v.channel c
    ∃ j g b t m, Reuse u key 4 (i+1) j g b t m ∧ g = i ∧ b = i+1 ∧ 1 < m ∧
      ∀ r, ∃ p l a e y, Sequence u 0 s r 0 j p l a e y := by
  let key : ForwardCredit.Key := ⟨0,0,0,c,s,0⟩
  let u := v.channel c
  have high : 4 ≤ (launch.slice c).ticket 0 s 4 := Nat.le_of_eq (hits c s).2.1.symm
  obtain ⟨j,g,b,t,m,cert⟩ := Native.reuse u (coldChannel v h.cold c) key h.reuse (hits c s).1 high
  have paid : Extra.Fifo.applied u 0 s (g+1) = m := cert.actual.cover.amount.2
  have min : 2 ≤ m := realAmount (coldChannel v h.cold c) cert.actual.cover.amount
  have g1 := cert.actual.clocks
  have gi : g = i := by
    by_cases lt : g < i
    · have early : Extra.Fifo.applied u 0 s (g+1) = 0 := (h.firstPayment.small (g+1) lt).unpaid
      omega
    · omega
  have ticket : (launch.slice c).ticket key.domain key.source 4 = 4 := (hits c s).2.1
  obtain ⟨_,_,_,everyReader⟩ :=
    cert.actual.allReaders (coldChannel v h.cold c) 0 (by rw [ticket]; decide) (by rw [ticket])
  exact ⟨j,g,b,t,m,cert,gi,by omega,by omega,everyReader⟩

theorem obstruction (c : D) (s : S) :
    ∃ v i, Defect c s v i ∧ Solution Checked v ∧
      Global launch (tape v.offer (i+2)) (v.state (i+2)) ∧
      At Checked v (i+2) ∧ ¬ Exact c s (v.state (i+2) c) ∧
      Eventually (fun j => v.Finished j ∧ At Checked v j ∧ ¬ Exact c s (v.state j c)) := by
  obtain ⟨v,i,h⟩ := refute c s
  have sol := verified v h.cold h.fair
  obtain ⟨m,after⟩ := sol.finish
  refine ⟨v,i,h,sol,(sol.prefixes _).1,(sol.prefixes _).2,(h.persistent _ (Nat.le_refl _)).2,
    max m (i+2),fun n le => ?_⟩
  exact ⟨(after n (by omega)).1,(after n (by omega)).2,(h.persistent n (by omega)).2⟩

theorem notUniversal (c : D) (s : S) :
    ¬ (∀ {p z}, Global launch p z → Exact c s (z c)) := by
  intro all
  obtain ⟨_,_,_,_,hit,_,bad,_⟩ := obstruction c s
  exact bad (all hit)

#assert_proof_axioms firstPossible
#assert_proof_axioms noIntermediate
#assert_proof_axioms Defect.blocks
#assert_proof_axioms Defect.covered
#assert_proof_axioms obstruction
#assert_proof_axioms notUniversal
end Trial
end Q1.Progress.Native
