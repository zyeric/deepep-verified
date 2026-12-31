import BFinitePast

namespace Q1.Progress.Native.Joint
open Extra.Fifo (report)
variable {B : Launch} {p : List Choice} {z : Pair.State} {u v : Pair.Trace B}
variable {c d : D} {s : S} {r : R} {n q t j m : Nat}

theorem finiteReport (ran : Global B p z)
    (passed : q < (((z c).cut (B.slice c)).port d r).report s) :
    ∃ sub arrival inspect close store, ∀ v : Pair.Trace B, Realizes v p →
      Readout (v.channel c) d s r q p.length sub arrival inspect close store ∧
      ∀ M a b i k h, Sequence (v.channel c) d s r q M a b i k h →
        sub = a ∧ arrival = b ∧ inspect = i ∧ close = k ∧ store = h := by
  obtain ⟨start,saved,_⟩ := preserve ran
  have base : Realizes (extend B p) p := ⟨start,saved⟩
  have all (v : Pair.Trace B) (e : Realizes v p) :
      ∃ a b i k h, Readout (v.channel c) d s r q p.length a b i k h := by
    apply readout (coldChannel v e.init c)
    change q < (((v.state p.length c).cut (B.slice c)).port d r).report s
    rw [e.finalState ran]
    exact passed
  obtain ⟨a,b,i,k,h,one⟩ := all _ base
  refine ⟨a,b,i,k,h,fun v e => ?_⟩
  have prior := one.path.clocks.2.2.2.2
  obtain ⟨a',b',i',k',h',two⟩ := all v e
  have eq := base.coincide e c
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq.sequence one.path prior two.path
  exact ⟨two,fun _ _ _ _ _ _ => eq.sequence one.path prior⟩

theorem finiteVote {x y : Pair.State} (ran : Global B p z) (before : j < p.length)
    (prev : Global B (p.take j) x) (next : Global B (p.take (j+1)) y)
    (rise : ((x c).scan d).issued s < ((y c).scan d).issued s)
    (amount : ((y c).scan d).issued s = m)
    (smaller : q < m) (r : R) :
    ∃ sub arrival inspect close store vote, ∀ v : Pair.Trace B, Realizes v p →
      Ballot (v.channel c) d s r q m j sub arrival inspect close store vote ∧
      ∀ a b i k h g, Ballot (v.channel c) d s r q m j a b i k h g →
        sub = a ∧ arrival = b ∧ inspect = i ∧ close = k ∧ store = h ∧ vote = g := by
  obtain ⟨start,saved,_⟩ := preserve ran
  have base : Realizes (extend B p) p := ⟨start,saved⟩
  have all (v : Pair.Trace B) (e : Realizes v p) :
      ∃ a b i k h g, Ballot (v.channel c) d s r q m j a b i k h g := by
    have init := coldChannel v e.init c
    have grant : Extra.Fifo.At (Extra.Fifo.issued (v.channel c) d s) j m := by
      change ((v.state j c).scan d).issued s < ((v.state (j+1) c).scan d).issued s ∧
        ((v.state (j+1) c).scan d).issued s = m
      rw [e.atCut (Nat.le_of_lt before) prev,e.atCut before next]
      exact ⟨rise,amount⟩
    exact ballot init (CreditBridge.support _ d s init grant smaller r)
  obtain ⟨a,b,i,k,h,g,one⟩ := all _ base
  refine ⟨a,b,i,k,h,g,fun v e => ?_⟩
  obtain ⟨a',b',i',k',h',g',two⟩ := all v e
  have eq := base.coincide e c
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq.ballotEq (Nat.le_of_lt before) one two
  exact ⟨two,fun _ _ _ _ _ _ => eq.ballotEq (Nat.le_of_lt before) one⟩

#assert_proof_axioms finiteReport
#assert_proof_axioms finiteVote
end Q1.Progress.Native.Joint
