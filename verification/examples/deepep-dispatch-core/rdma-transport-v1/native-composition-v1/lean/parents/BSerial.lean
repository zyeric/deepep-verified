import BSolo

/-! Either channel order works. This schedule only establishes
existence. The universal progress result uses no such ordering. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {p : List Choice} {z : Pair.State} {c d : D} {v w : Pair.Trace B}

theorem firstPart {n : Nat} (w0 : w.state 0 = Pair.initial B) (v0 : v.state 0 = Pair.initial B)
    (saved : tape w.offer n = tape v.offer n) (j) (lt : j < n) : w.offer j = v.offer j := by
  have same := (agrees w0 v0 saved (j+1) lt).1
  rw [tape_succ,tape_succ] at same
  exact List.singleton_inj.mp (List.append_inj_right' same rfl)

structure Serial (B : Launch) (p : List Choice) (z : Pair.State) (c d : D)
    (w : Pair.Trace B) (n : Nat) : Prop where
  extension : Continuation B p z w
  changeover : p.length < n
  first : ∀ j, p.length ≤ j → j < n →
    w.offer j = Choice.mk c (roundChoice (B.slice c) j)
  second : ∀ j, n ≤ j → w.offer j = Choice.mk d (roundChoice (B.slice d) j)
  frozen : ∀ j, p.length ≤ j → j ≤ n → w.state j d = z d
  done : Complete (B.slice c) ((w.channel c).cut n)
  stays : ∀ j, n ≤ j → w.state j c = w.state n c
  final : Eventually (CompleteHistory w)

theorem serial (ran : Global B p z) (diff : c ≠ d) :
    ∃ w n, Serial B p z c d w n := by
  let v := solo B p c
  have x : Exclusive B p z c v := soloTrace ran c
  obtain ⟨n,lt,done,_⟩ := x.ends
  let w := solo B (tape v.offer n) d
  have y : Exclusive B (tape v.offer n) (v.state n) d w :=
    soloTrace (allChannels v x.cold n) d
  have keep : tape w.offer n = tape v.offer n := by
    have eq := y.saved
    rwa [tape_length] at eq
  have eq := agrees y.cold x.cold keep
  have atN := (eq n (Nat.le_refl _)).2
  have complete : Complete (B.slice c) ((w.channel c).cut n) := by
    change Complete _ ((w.state n c).cut _)
    rw [atN]
    exact done
  have fair : w.Fair := by
    intro e
    by_cases h : e = c
    · subst e; exact fairAfter complete
    · have f : ∀ i j k : D, i ≠ j → k ≠ i → k = j := by decide
      have same := f c d e diff h
      subst e; exact y.fair
  have pEq := eq p.length (Nat.le_of_lt lt)
  have ext := continueAt (p := p) y.cold fair (pEq.1.trans x.saved)
  rw [pEq.2,x.anchor] at ext
  refine ⟨w,n,ext,lt,fun j ge small =>
    (firstPart y.cold x.cold keep j small).trans (x.choices j ge),?_,?_,complete,
    (w.channel c).stays complete,((combined w y.cold).2.2 fair).2⟩
  · intro j ge
    exact y.choices j (by rwa [tape_length])
  · intro j ge small
    exact (congrFun (eq j small).2 d).trans (x.quiet j ge d (Ne.symm diff))

theorem eitherOrder (ran : Global B p z) :
    (∃ w n, Serial B p z 0 1 w n) ∧ (∃ w n, Serial B p z 1 0 w n) :=
  ⟨serial ran (by decide),serial ran (by decide)⟩

#assert_proof_axioms firstPart
#assert_proof_axioms serial
#assert_proof_axioms eitherOrder
end Q1.Progress.Native.Joint
