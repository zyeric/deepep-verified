import BPublic

/-! An actual stale report will be retried at the same location and
with the exact same vector. The promise does not force a successful
round or a cut change within the retry bound. -/
namespace Q1.Progress.Native.Joint
open Extra.Reports (bad)
variable {B : Launch} {v : Pair.Trace B} {c : D} {base budget k : Nat}

theorem Delay.retried (h : Delay v c base budget) (lo : base ≤ k) (hi : k < base+budget) :
    let t := turn c (bad k)
    let u := v.channel c
    let w := Word.report 0 (Extra.Rows.row k) 0
    ∃ j, t < j ∧ j ≤ t+36 ∧ u.site j = u.site t ∧
      (∀ l, (u.state j).asks (B.slice c) l (u.site j) =
        (u.state t).asks (B.slice c) l (u.site t)) ∧
      (u.state j).asks (B.slice c) 0 (u.site j) = some w ∧
      Extra.ExactAt u j ∧ u.values t w 0 = 0 ∧ 4 ≤ u.values j w 0 := by
  let t := turn c (bad k)
  let u := v.channel c
  let w := Word.report 0 (Extra.Rows.row k) 0
  obtain ⟨_,_,ask,low,live,_⟩ := h.calls k lo hi
  obtain ⟨j,le,bound,site,each,exact⟩ := h.joint c t
  have fresh : u.values j w 0 = w.value (u.cut j) := congrFun (congrFun exact w) 0
  have high : 4 ≤ u.values j w 0 := by
    rw [fresh]
    exact Nat.le_trans (Nat.le_of_eq live.symm) (((u.grows le).port 0 (Extra.Rows.row k)).report 0)
  have later : t < j := Nat.lt_of_le_of_ne le (by
    intro eq
    subst j
    have small : u.values t w 0 = 0 := low
    omega)
  exact ⟨j,later,bound,site,each,(each 0).trans ask,exact,low,high⟩

#assert_proof_axioms Delay.retried
end Q1.Progress.Native.Joint
