import O1Final
import O1Ledger

namespace Q1.Progress.Output
variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n m : Nat}
variable {e f : Item}

theorem earlierCopy {a : Input} {u : Run a} {s : S} {q j i q' j' i' : Nat}
    (x : Copy u d r s q j i) (y : Copy u d r s q' j' i') (lt : q < q') :
    i < i' ∧ j < j' := by
  have le := Nat.lt_of_lt_of_eq lt (copyStep y.event).2.1.symm
  have order := crosses (monotone u d r s).2.1 x.input le
  have gt := Nat.lt_of_lt_of_le x.output.2 (issuedMono u d r _ _ order)
  exact ⟨order,Nat.lt_of_lt_of_eq gt y.index⟩

theorem stableSubsequence (x : Actual v d r n e) (y : Actual v d r m f)
    (channel : e.point.channel = f.point.channel) (source : e.source = f.source)
    (lt : (e.key B).2 < (f.key B).2) : e.clock < f.clock ∧ e.point.index < f.point.index := by
  rcases e with ⟨⟨c,j⟩,s,q,t,i⟩
  rcases f with ⟨⟨c',j'⟩,s',q',t',i'⟩
  dsimp only at channel source
  subst c' s'
  simp only [Item.key] at lt
  have lt : t < t' := Nat.lt_of_add_lt_add_left lt
  apply earlierCopy x.action y.action
  have left := x.member
  have right := y.member
  dsimp only at left right
  rw [← x.locate,← y.locate]
  dsimp only
  let a := B.slice c
  rcases Nat.lt_trichotomy (a.ticket d s t) (a.ticket d s t') with l|e|g
  · exact l
  · exact (Nat.ne_of_lt lt (ticketUnique left right e)).elim
  · have rev := (a.ordered d s).rel_getElem_of_lt (a.ticket_lt right) (a.ticket_lt left) g
    rw [a.lookup right,a.lookup left] at rev
    exact (Nat.lt_asymm lt rev).elim

theorem survives (x : Actual v d r n e) (le : n ≤ m) : Actual v d r m e :=
  ⟨x.member,x.locate,x.action,Nat.lt_of_lt_of_le x.consumed (takenMono _ _ _ n m le)⟩

#assert_proof_axioms stableSubsequence
#assert_proof_axioms survives
end Q1.Progress.Output
