import BFixedRow

/-! Direct finite replay clients. Witnesses are quantified before the
realization of a prefix. Thus a completion proof cannot choose a different
payment or a different delivery retroactively. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (report)
variable {B : Launch} {p : List Choice} {z x y : Pair.State} {u v : Pair.Trace B}
variable {c d : D} {s : S} {r : R} {n q t : Nat}

structure Realizes (v : Pair.Trace B) (p : List Choice) : Prop where
  init : v.state 0 = Pair.initial B
  keeps : tape v.offer p.length = p

theorem Realizes.coincide (a : Realizes u p) (b : Realizes v p) (c : D) :
    CommonPast (u.channel c) (v.channel c) p.length :=
  samePast a.init b.init (a.keeps.trans b.keeps.symm) c

theorem Realizes.atCut (a : Realizes u p) (le : n ≤ p.length) (atN : Global B (p.take n) z) :
    u.state n = z := by
  have reached := allChannels _ a.init n
  rw [← take_tape u.offer le,a.keeps] at reached
  exact Option.some.inj (reached.symm.trans atN)

theorem Realizes.finalState (a : Realizes u p) (ran : Global B p z) : u.state p.length = z := by
  apply a.atCut (Nat.le_refl _)
  rwa [List.take_length]

theorem Realizes.pack (a : Realizes u p) (lt : n < p.length)
    (prev : Global B (p.take n) x) (next : Global B (p.take (n+1)) y)
    (edge : Packed (x c) (y c) s t) : CreditBridge.Pack (u.channel c) s t n := by
  change Packed (u.state n c) (u.state (n+1) c) s t
  rw [a.atCut (Nat.le_of_lt lt) prev,a.atCut lt next]
  exact edge

theorem finiteBill (ran : Global B p z) (lt : n < p.length)
    (prev : Global B (p.take n) x) (next : Global B (p.take (n+1)) y)
    (edge : Packed (x c) (y c) s t) (hit : t ∈ (B.slice c).tokens d s)
    (big : 4 ≤ (B.slice c).ticket d s t) :
    ∃ j i h w m, ∀ v : Pair.Trace B, Realizes v p →
      Permitted B c (v.channel c) d s t n j i h w m ∧
      ∀ j' i' h' w' m', Receipt (v.channel c) d s t n j' i' h' w' m' →
        j = j' ∧ i = i' ∧ h = h' ∧ w = w' ∧ m = m' := by
  obtain ⟨start,saved,_⟩ := preserve ran
  have base : Realizes (extend B p) p := ⟨start,saved⟩
  have all (v : Pair.Trace B) (r : Realizes v p) :=
    ((safeAt v r.init p.length).channels c).pack _ lt d s t (r.pack lt prev next edge) hit big
  obtain ⟨j,i,h,w,m,one⟩ := all _ base
  refine ⟨j,i,h,w,m,fun v r => ?_⟩
  have same := base.coincide r c
  obtain ⟨j',i',h',w',m',two⟩ := all v r
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := same.receiptEq one.bill lt two.bill
  exact ⟨two,fun _ _ _ _ _ => two.bill.unique⟩

theorem finiteEpoch (ran : Global B p z) (reuse : 4 ≤ q)
    (marked : CreditBridge.covered (z c) d s q) :
    ∃ x, ∀ v : Pair.Trace B, Realizes v p →
      (∀ M, p.length ≤ M → Epoch B c (v.channel c) d s q M x) ∧
      ∀ M y, Epoch B c (v.channel c) d s q M y → x = y := by
  obtain ⟨start,saved,_⟩ := preserve ran
  have base : Realizes (extend B p) p := ⟨start,saved⟩
  have all (v : Pair.Trace B) (r : Realizes v p) : ∃ x, Epoch B c (v.channel c) d s q p.length x := by
    have on : CreditBridge.covered (v.state p.length c) d s q := by rw [r.finalState ran]; exact marked
    exact (((safeAt v r.init p.length).channels c).bitmap d s q on).epoch reuse
  obtain ⟨x,one⟩ := all _ base
  refine ⟨x,fun v r => ?_⟩
  obtain ⟨y,two⟩ := all _ r
  have eq := base.coincide r c
  obtain rfl := eq.epochEq one two
  exact ⟨fun _ le => { two with marked := Nat.lt_of_lt_of_le two.marked le },
    fun _ _ => eq.epochEq one⟩

#assert_proof_axioms Realizes.coincide
#assert_proof_axioms Realizes.atCut
#assert_proof_axioms Realizes.finalState
#assert_proof_axioms Realizes.pack
#assert_proof_axioms finiteBill
#assert_proof_axioms finiteEpoch
end Q1.Progress.Native.Joint
