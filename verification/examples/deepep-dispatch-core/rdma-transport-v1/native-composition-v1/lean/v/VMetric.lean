import VPlan

/-! A quantitative refinement of the backward scan argument. -/
namespace Q1.Progress.Viability
variable {m : Mode} {b b' : Scanner} {p p' : Ports} {o : ScanRead}
  {r j : R} {k : Nat}

def Within (m : Mode) (b : Scanner) (p : Ports) (k : Nat) :=
  Aligned b ∨ ∃ r : R, phase b ≤ 2 * r.val ∧ CanRead m p r ∧ 2 * r.val + 1 ≤ phase b + k

theorem firstIndex {pred : R → Bool} (hit : (List.finRange 8).find? pred = some r)
    (can : pred j = true) : r.val ≤ j.val := by
  obtain ⟨_,xs,ys,eq,prior⟩ := List.find?_eq_some_iff_append.mp hit
  have size : xs.length < (List.finRange 8).length := by rw [eq]; simp
  have found : (List.finRange 8)[xs.length] = r := by
    have h := congrArg (fun q => q[xs.length]?) eq
    simp only [List.getElem?_eq_getElem size,List.getElem?_append_right (Nat.le_refl _)] at h
    simpa using h
  have pos : r.val = xs.length := by
    have h := congrArg Fin.val found
    simp at h
    exact h.symm
  apply Nat.le_of_not_gt
  intro before
  have earlier : j.val < xs.length := by omega
  have atJ : (List.finRange 8)[j.val]'(by simp) = j := by simp
  have mem : j ∈ xs := by
    have h := congrArg (fun q => q[j.val]?) eq
    rw [List.getElem?_eq_getElem (by simp),atJ,List.getElem?_append_left earlier] at h
    exact List.mem_of_getElem? h.symm
  have h := prior _ mem
  simp [can] at h

theorem least (eq : target m b p = some r) (later : phase b ≤ 2 * j.val)
    (fit : CanRead m p j) : r.val ≤ j.val := by
  unfold target at eq
  exact firstIndex eq (decide_eq_true ⟨later,fit⟩)

theorem cost_iff (m d b p k) :
    Within m b p k ↔ Good m b p ∧ (plan m d b p).length ≤ k := by
  by_cases aligned : Aligned b
  · simp [Within,Good,plan,aligned]
  by_cases win : Window m b p
  · obtain ⟨r,found,le,can⟩ := chosen win
    have sz : (plan m d b p).length = 2 * r.val - phase b + 1 := by
      simp [plan,aligned,found,code]
    rw [sz]
    constructor
    · rintro (bad | ⟨j,earlier,ok,bound⟩)
      · contradiction
      have l := least found earlier ok
      exact ⟨.inr win,by omega⟩
    · exact fun h => .inr ⟨r,le,can,by omega⟩
  · constructor
    · rintro (bad | ⟨j,le,can,_⟩)
      · contradiction
      exact False.elim (win ⟨j,le,can⟩)
    · exact fun h => False.elim (win (h.1.resolve_left aligned))

theorem shiftWithin (same : ∀ l, blank b' l = blank b l)
    (step : phase b ≤ phase b' ∧ phase b' ≤ phase b + 1)
    (mono : ∀ r, (p r).retired = true → (p' r).retired = true)
    (next : Within m b' p' k) : Within m b p (k+1) := by
  rcases next with ok | ⟨r,le,can,cost⟩
  · exact .inl (alignedPast same ok)
  refine .inr ⟨r,by omega,?_,by omega⟩
  rcases can with old | live
  · exact .inl old
  right
  cases h : (p r).retired
  · rfl
  · rw [mono r h] at live; contradiction

theorem scanWithin (bound : b.cursor ≤ 8) (possible : ∀ f, b.flags = some f → b.cursor < 8)
    (honest : m = .fresh → ∀ j, (p j).retired = true → ∀ l, o.flag l j = true)
    (legal : b.exited = false → b.cursor = 8 → Votes b)
    (ok : Within m (b.tick p o) p k) : Within m b p (k+1) := by
  cases live : b.exited with
  | true =>
    have eq : b.tick p o = b := by simp [Scanner.tick,live]
    rw [eq] at ok
    exact shiftWithin (fun _ => rfl) ⟨Nat.le_refl _,Nat.le_succ _⟩ (fun _ h => h) ok
  | false =>
    by_cases lo : b.cursor < 8
    · let x : R := ⟨b.cursor,lo⟩
      have step := (phase_next live lo p o).1
      have bridge (eq : ∀ l, blank (b.tick p o) l = blank b l) : Within m b p (k+1) :=
        shiftWithin eq ⟨by omega,by omega⟩ (fun _ h => h) ok
      cases held : b.flags with
      | some f =>
        apply bridge
        simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte,lo,held]
        exact blankVisit held p o x
      | none =>
        by_cases can : CanRead m p x
        · exact .inr ⟨x,by simp [phase,x,held],can,by simp [phase,x,held]⟩
        have fresh : m = .fresh := by
          cases m <;> first | rfl | exact False.elim (can (.inl rfl))
        have stopped : (p x).retired = true := by
          cases e : (p x).retired <;> first | rfl | exact False.elim (can (.inr e))
        apply bridge
        simp only [Scanner.tick,live,Bool.false_eq_true,↓reduceIte,lo,held]
        exact blankObserve held p o x (honest fresh x stopped) stopped
    · have off : b.flags = none := by
        cases e : b.flags with
        | none => rfl
        | some f => exact False.elim (lo (possible _ e))
      left
      intro s h
      exact whenEmpty (legal live (by omega) s ((blank_iff _ _).mp h).1) off s h

#assert_proof_axioms cost_iff
#assert_proof_axioms scanWithin
end Q1.Progress.Viability
