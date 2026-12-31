import MNVote

/-! Read the raw flag offers within one scan. A zero may come from
a still-live port or an explicit zero on a retired port. Loads of
report words, samples at other sites, and abandoned old scans do
not enter the record. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Ballot
open N9.CoordinatorWindow.Projected (activeLane)
open Viability (Aligned blank phase)
open CreditBridge (board)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {a : Input} {u : Run a}
  {r : R} {d : D} {l : L} {n i : Nat}

def ZeroAt (u : Run a) (d : D) (i : Nat) (l : L) :=
  ∃ r, RetirementProbe u d i r ∧
    (((u.state i).ports d r).retired = false ∨ (u.offer i).sample l = some 0)

def Close (u : Run a) (d : D) (i : Nat) :=
  u.site i = .scan d ∧ (board u d i).exited = false ∧ 8 ≤ (board u d i).cursor

def Recorded (u : Run a) (d : D) (n : Nat) (l : L) :=
  ∃ j, j < n ∧ ZeroAt u d j l ∧ ∀ k, j < k → k < n → ¬ Close u d k

theorem recorded_succ :
    Recorded u d (i+1) l ↔ ZeroAt u d i l ∨ (Recorded u d i l ∧ ¬ Close u d i) := by
  constructor
  · rintro ⟨j,lt,hit,openAt⟩
    by_cases eq : j = i
    · exact .inl (eq ▸ hit)
    have earlier : j < i := by omega
    exact .inr ⟨⟨j,earlier,hit,fun k h hk => openAt k h (Nat.lt_succ_of_lt hk)⟩,
      openAt i earlier (Nat.lt_succ_self _)⟩
  rintro (hit | ⟨⟨j,lt,hit,openAt⟩,off⟩)
  · exact ⟨i,Nat.lt_succ_self _,hit,by intro k h hk; omega⟩
  refine ⟨j,Nat.lt_succ_of_lt lt,hit,?_⟩
  intro k h hk
  by_cases eq : k = i
  · exact eq.symm ▸ off
  exact openAt k h (by omega)

theorem probe_skip (probe : RetirementProbe u d i r) (l : L) :
    ¬ ZeroAt u d i l ↔
      (scanRead (u.values i) d).flag l r = true ∧ ((u.state i).ports d r).retired = true := by
  have uniq : ZeroAt u d i l ↔
      ((u.state i).ports d r).retired = false ∨ (u.offer i).sample l = some 0 := by
    constructor
    · rintro ⟨q,other,hit⟩
      have eq : q = r := Fin.ext (other.2.2.2.symm.trans probe.2.2.2)
      exact eq ▸ hit
    exact fun hit => ⟨r,probe,hit⟩
  rw [uniq]
  cases ret : ((u.state i).ports d r).retired with
  | false => simp
  | true =>
    have high : (Word.retired d r).value (u.cut i) = 1 := by
      change ((u.state i).ports d r).retired.toNat = 1
      rw [ret]; rfl
    have got := Q1.Progress.Evening.Interval.value (probe.ask l)
    rw [probe.1,high] at got
    cases h : (u.offer i).sample l with
    | none =>
      simp [scanRead,got,h,Q1.Progress.Evening.Interval.clip,Q1.Progress.Evening.Interval.floorAt]
    | some x =>
      cases x <;> simp [scanRead,got,h,Q1.Progress.Evening.Interval.clip,
        Q1.Progress.Evening.Interval.floorAt]

theorem closeClears (cold : u.state 0 = World.initial a)
    (large : 8 ≤ (board u d i).cursor) (l : L) :
    blank (board u d i).finish l = true := by
  have off : (board u d i).flags = none := by
    cases h : (board u d i).flags with
    | none => rfl
    | some f => exact False.elim (Nat.not_lt_of_ge large
        (CreditBridge.Lift.possible u d cold i f h))
  unfold Scanner.finish
  split
  · rename_i empty
    exact (Viability.blank_iff _ _).mpr
      ⟨(Scanner.empty_iff _).mp empty l,by simp [off]⟩
  rfl

theorem blankStep (cold : u.state 0 = World.initial a) (d : D) (i : Nat) (l : L) :
    blank (board u d (i+1)) l = true ↔
      ¬ ZeroAt u d i l ∧ (blank (board u d i) l = true ∨ Close u d i) := by
  by_cases site : u.site i = .scan d
  · change blank ((u.state (i+1)).scan d) l = true ↔ _
    rw [Extra.scanStep d i site]
    change blank ((board u d i).tick _ _) l = true ↔ _
    cases live : (board u d i).exited with
    | true =>
      have no : ¬ ZeroAt u d i l := by
        rintro ⟨_,h,_⟩
        exact Bool.noConfusion (live.symm.trans h.2.1)
      simp [Scanner.tick,live,no,Close]
    | false =>
      by_cases room : (board u d i).cursor < 8
      · have stay : ¬ Close u d i := fun h => Nat.not_le_of_lt room h.2.2
        cases held : (board u d i).flags with
        | none =>
          let q : R := ⟨(board u d i).cursor,room⟩
          have probe : RetirementProbe u d i q := ⟨site,live,held,rfl⟩
          rw [probe_skip probe l]
          simp only [Scanner.tick,live,Bool.false_eq_true,room,↓reduceIte,↓reduceDIte,held,stay,or_false]
          rw [blankObserve_iff,Viability.blank_iff]
          simp only [held,reduceCtorEq,false_implies,implies_true,and_true]
          exact and_comm
        | some f =>
          have no : ¬ ZeroAt u d i l := by
            rintro ⟨_,h,_⟩
            have bad := held.symm.trans h.2.2.1
            contradiction
          simp only [Scanner.tick,live,Bool.false_eq_true,room,↓reduceIte,↓reduceDIte,held,stay,or_false,
            no,not_false_eq_true,true_and]
          rw [Viability.blankVisit held]
      · have large := Nat.le_of_not_gt room
        have done : Close u d i := ⟨site,live,large⟩
        have no : ¬ ZeroAt u d i l := by
          rintro ⟨q,h,_⟩
          have eq : (board u d i).cursor = q.val := h.2.2.2
          exact room (eq.symm ▸ q.isLt)
        simp [Scanner.tick,live,room,no,done,closeClears cold large l]
  · have no : ¬ ZeroAt u d i l := by rintro ⟨_,h,_⟩; exact site h.1
    simp [board,Extra.scanFrame d i site,no,Close,site]

theorem blank_iff_unrecorded (cold : u.state 0 = World.initial a) (d : D) (n : Nat) (l : L) :
    blank (board u d n) l = true ↔ ¬ Recorded u d n l := by
  induction n with
  | zero =>
    have init : blank (board u d 0) l = true := by unfold board; rw [cold]; rfl
    simp [init,Recorded]
  | succ i ih =>
    rw [blankStep cold,ih,recorded_succ]
    by_cases done : Close u d i <;> simp [done]

#assert_proof_axioms recorded_succ
#assert_proof_axioms probe_skip
#assert_proof_axioms closeClears
#assert_proof_axioms blankStep
#assert_proof_axioms blank_iff_unrecorded

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Ballot
