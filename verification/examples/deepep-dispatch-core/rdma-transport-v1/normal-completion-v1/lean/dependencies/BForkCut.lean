import BObserveFork

namespace Q1.Progress.Native.Joint.Observe
open Routed (recorded)
variable {a : Input} {u : Run a} {p : List Choice} {z : Pair.State} {w : Pair.Trace recorded}
variable {x y : Stamp} {c e : D} {fuel i n : Nat}

theorem denseFour (c : D) : 4 ∈ (recorded.slice c).tokens 0 0 ∧
    (recorded.slice c).ticket 0 0 4 = 4 := by
  rcases two c with eq|eq <;> subst c <;> decide +kernel

theorem denseZero (c : D) : 0 ∈ (recorded.slice c).tokens 0 0 ∧
    (recorded.slice c).ticket 0 0 0 = 0 := by
  rcases two c with eq|eq <;> subst c <;> decide +kernel

theorem fourToken (paid : Epoch recorded c (trace c) 0 0 4 n x) : x.token = 4 :=
  ticketUnique paid.original.hit (denseFour c).1 (paid.original.ticket.trans (denseFour c).2.symm)

theorem responds (c : D) (fuel : Nat) :
    (inspect c fuel).reached = true ↔ CreditBridge.covered ((trace c).state (inspect c fuel).cut) 0 0 4 := by
  change bit 4 (collect c fuel).last.world = true ↔ _
  rw [(faithful c fuel).1.pos,present]; rfl

theorem bounded (c : D) (fuel : Nat) :
    (inspect c fuel).reached = true ↔
      ∃ i, i ≤ fuel ∧ CreditBridge.covered ((trace c).state i) 0 0 4 := by
  have h := faithful c fuel
  rw [responds]
  refine ⟨fun on => ⟨_,h.2.1,on⟩,?_⟩
  rintro ⟨i,le,on⟩
  have eq : i ≤ (collect c fuel).last.attempts ∨ (collect c fuel).last.attempts < fuel := by omega
  rcases eq with lo|hi
  · exact CreditBridge.coveredMono _ 0 0 lo on
  · exact (responds c fuel).mp (h.2.2 hi)

theorem anchor (branch : ArchivedFork p z c e whole w x y) (fuel) :
    (inspect c fuel).reached = true ↔ p.length ≤ fuel := by
  have old := (branch.before whole branch.paths.tape.1).1
  have event := old.installed.marked.fresh
  have pos := branch.atFour
  rw [bounded]
  constructor
  · rintro ⟨i,le,on⟩
    have late : x.mark < i := Nat.lt_of_not_ge fun early =>
      event.1 (CreditBridge.coveredMono _ _ _ early on)
    omega
  · intro large; exact ⟨x.mark+1,by omega,event.2⟩

theorem exactCut (branch : ArchivedFork p z c e whole w x y)
    (good : (inspect c fuel).reached = true) : (inspect c fuel).cut = p.length := by
  have old := (branch.before whole branch.paths.tape.1).1
  have event := old.installed.marked.fresh
  have pos := branch.atFour
  have lo : x.mark < (inspect c fuel).cut := Nat.lt_of_not_ge fun early =>
    event.1 (CreditBridge.coveredMono _ _ _ early ((responds _ _).mp good))
  have hi : ¬ x.mark+1 < (inspect c fuel).cut := fun lt =>
    Bool.false_ne_true (((faithful c fuel).1.earlier _ lt).symm.trans ((present _ _).mpr event.2))
  omega

theorem certifies (diff : c ≠ e) (good : (inspect c fuel).reached = true) :
    ∃ w x y, ArchivedFork (tape whole.offer (inspect c fuel).cut) (whole.state (inspect c fuel).cut)
      c e whole w x y := by
  obtain ⟨p,z,w,x,y,branch⟩ := archivedFork diff
  refine ⟨w,x,y,?_⟩
  rw [exactCut branch good,branch.paths.actual.same,branch.paths.actual.anchor]
  exact branch

#assert_proof_axioms denseFour
#assert_proof_axioms denseZero
#assert_proof_axioms fourToken
#assert_proof_axioms responds
#assert_proof_axioms bounded
#assert_proof_axioms anchor
#assert_proof_axioms exactCut
#assert_proof_axioms certifies
end Q1.Progress.Native.Joint.Observe
