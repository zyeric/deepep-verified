import BHistory
import BPair

/-! Token and wrap witnesses from the actual trace, never scheduled as premises. -/
namespace Q1.Progress.Native
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {q i j k n m p l h t v z : Nat}

theorem packedAt (cold : u.state 0 = World.initial a)
    (done : Complete a (u.cut z)) (small : t < a.count s) :
    ∃ n, n < z ∧ Packed (u.state n) (u.state (n+1)) s t ∧
      (∀ b, b ≤ n → ((u.state b).tx s).packed t = false) := by
  let f := fun b => ((u.state b).tx s).packed t
  have start : f 0 = false := by simp only [f,cold]; rfl
  have full : ((u.state z).tx s).joined a s = true := done.joined s
  unfold Tx.joined at full
  have hit : f z = true := (of_decide_eq_true full t (List.mem_range.mpr small)).1
  obtain ⟨n,_,lt,prev,ne⟩ :=
    boundary (f := f) (Nat.zero_le z) (show f z ≠ f 0 by rw [start,hit]; decide)
  have before (b) (le : b ≤ n) : f b = false := (prev b (Nat.zero_le _) le).trans start
  rw [before n (Nat.le_refl _)] at ne
  exact ⟨n,lt,⟨before n (Nat.le_refl _),(show f (n+1) = true by cases e : f (n+1) <;> simp_all)⟩,before⟩

def Wrapped (u : Run a) (d : D) (s : S) (t z : Nat) :=
  ∃ n j i h v m, n < z ∧ Witness u d s t n j i h v m

theorem wrap (cold : u.state 0 = World.initial a)
    (done : Complete a (u.cut z)) (hit : t ∈ a.tokens d s) (many : 4 ≤ a.ticket d s t) :
    Wrapped u d s t z := by
  obtain ⟨n,lt,packed,_⟩ := packedAt cold done (((a.mem _ _ _).mp hit).1)
  have room : a.ticket d s t < cache u d s t (n+1) + 4 :=
    ((frame (u.reached n) (u.step n)).packSite packed).2 d hit |>.1
  obtain ⟨j,i,h,v,m,wit⟩ := witness cold packed hit (by omega)
  exact ⟨n,j,i,h,v,m,lt,wit⟩

theorem everyWrap (cold : u.state 0 = World.initial a) (done : Complete a (u.cut z))
    (low : 4 ≤ q) (hi : q < a.total d s) :
    ∃ t, t ∈ a.tokens d s ∧ a.ticket d s t = q ∧ Wrapped u d s t z := by
  obtain ⟨t,hit,id⟩ := a.atTicket hi
  exact ⟨t,hit,id,wrap cold done hit (id.symm ▸ low)⟩

theorem routeOf (seq : Sequence u d s r q j p l i k h) (hit : t ∈ a.tokens d s)
    (eq : a.ticket d s t = q) :
    u.event d r i = some (.inspect s q (q%4) (a.flags s d t)) ∧
    ((a.flags s d t).testBit r.val = false → Skips u d r s k q) ∧
    ((a.flags s d t).testBit r.val = true →
      ∃ b, i < b ∧ b < k ∧ Copies u d r s b q ∧ Waits u d r s k q) := by
  subst q
  refine ⟨?_,?_⟩
  · rw [← maskOf hit r]
    exact seq.inspect.2.2
  · rw [← a.routed r hit]
    rcases seq.route with ⟨off,_,skip⟩ | ⟨on,path⟩
    · exact ⟨fun _ => skip,fun on => (Bool.false_ne_true (off.symm.trans on)).elim⟩
    · exact ⟨fun off => (Bool.false_ne_true (off.symm.trans on)).elim,fun _ => path⟩

theorem pairWrap {b : Launch} (v : Pair.Trace b) (cold : v.state 0 = Pair.initial b)
    (done : v.Finished z) (c d s : D) (low : 4 ≤ q) (hi : q < (b.slice c).total d s) :
    ∃ t, t ∈ (b.slice c).tokens d s ∧ (b.slice c).ticket d s t = q ∧
      Wrapped (v.channel c) d s t z :=
  everyWrap (coldChannel v cold c) (done.complete c) low hi

theorem nonempty (v : Pair.Trace Routed.recorded) (cold : v.state 0 = Pair.initial Routed.recorded)
    (done : v.Finished z) (c d s : D) :
    ∃ t, t ∈ (Routed.recorded.slice c).tokens d s ∧ (Routed.recorded.slice c).ticket d s t = 4 ∧
      Wrapped (v.channel c) d s t z :=
  pairWrap v cold done c d s (Nat.le_refl _) (Routed.demands c d s).2

#assert_proof_axioms packedAt
#assert_proof_axioms wrap
#assert_proof_axioms everyWrap
#assert_proof_axioms routeOf
#assert_proof_axioms pairWrap
#assert_proof_axioms nonempty
end Q1.Progress.Native
