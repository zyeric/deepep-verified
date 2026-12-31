import BTrial

/-! The first nonzero application isolates the first time an intervening
credit value can be returned in this column. Other comparisons are not
assumed to have a Joint simulation, even earlier in the trace. -/
namespace Q1.Progress.Native.Trial
open Extra.Fifo (applied)
variable {c : D} {s : S}

structure Before (c : D) (s : S) (x : World) : Prop where
  unpaid : x.heads s 0 = 0
  cache : ∀ w, (x.tx s).cache 0 w = 0
  openToken : (x.tx s).packed 4 = false
  onlyZero : ∀ o, creditRead (launch.slice c) x o s 0 = 0

theorem before {x : World} (hx : World.Reach (launch.slice c) x) (empty : x.heads s 0 = 0) :
    Before c s x := by
  have ok := (World.valid hx).tx s
  refine ⟨empty,?_,?_,?_⟩
  · intro w
    have := ok.cache 0 w
    omega
  · apply Bool.eq_false_iff.mpr
    intro packed
    have h := (ok.admitted 4 packed).2.2 0 (hits c s).1
    rw [empty,(hits c s).2.1] at h
    omega
  · intro o
    have eq : Word.value (x.cut (launch.slice c)) (.credit 0 s) = 0 := empty
    simp only [creditRead,World.values,eq]
    split
    · cases o.site <;> simp
    · rfl

structure First (c : D) (s : S) (u : Run (launch.slice c)) (i : Nat) : Prop where
  small : ∀ j, j ≤ i → Before c s (u.state j)
  act : u.site i = .apply 0 s
  threshold : 2 ≤ (u.state (i+1)).heads s 0
  unchanged : (u.state (i+1)).tx s = (u.state i).tx s

theorem first (u : Run (launch.slice c)) (cold : u.state 0 = World.initial (launch.slice c))
    (fair : u.Fair) (s : S) : ∃ i, First c s u i := by
  obtain ⟨n,later⟩ := fair.terminates
  have hi : (launch.slice c).total 0 s ≤ applied u 0 s n + 4 :=
    ((later n (Nat.le_refl _)).links 0 s).2.2.2.2
  rw [(size c s).2.1] at hi
  have start : applied u 0 s 0 = 0 := by rw [Extra.Fifo.applied,cold]; rfl
  obtain ⟨i,_,lo,up⟩ := Extra.Fifo.find (n := n) (t := 0) start (by omega)
  have amount : Extra.Fifo.At (applied u 0 s) i (applied u 0 s (i+1)) :=
    ⟨Nat.lt_of_le_of_lt lo up,rfl⟩
  have act := (Extra.Fifo.credit u 0 s cold amount).1
  refine ⟨i,?_,act,realAmount cold amount,?_⟩
  · intro j le
    have low : applied u 0 s j ≤ applied u 0 s i := ((u.grows le).link 0 s).applied
    exact before (u.reached j) (show applied u 0 s j = 0 by omega)
  · change (u.offer i).site = .apply 0 s at act
    rw [(frame (u.reached i) (u.step i)).tx,act]
    rfl

def Exact (c : D) (s : S) (x : World) : Prop :=
  ∃ z : ForwardCredit.State 8,
    ForwardCredit.Reached ((spec (launch.slice c) ⟨0,0,0,c,s,0⟩).column s) z ∧
    z.observed (Input.warp 4) = (x.tx s).cache 0 (Input.warp 4)

theorem exactZero {x : World} (eq : (x.tx s).cache 0 (Input.warp 4) = 0) : Exact c s x := by
  refine ⟨_,.initial,?_⟩
  rw [eq]; rfl

theorem notOne {x : World} (eq : (x.tx s).cache 0 (Input.warp 4) = 1) : ¬ Exact c s x := by
  rintro ⟨z,r,e⟩
  exact incompatible r _ (e.trans eq)

#assert_proof_axioms before
#assert_proof_axioms first
#assert_proof_axioms exactZero
#assert_proof_axioms notOne
end Q1.Progress.Native.Trial
