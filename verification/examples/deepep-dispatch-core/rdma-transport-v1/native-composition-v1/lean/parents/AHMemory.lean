import AHShape

/-! Exact membership is derived from earlier stages of this same trace.
This is what converts a B read-from witness into an F2 observation. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

variable {a : Input} {u : Run a} {c d : D} {s : S} {r : R} {i n : Nat}
  {x y z : F} {g : Spec 8} {op : A} {xs : List Frame}

structure Preserves (x y : F) : Prop where
  reports : ∀ r k, k ∈ x.book.seen r → k ∈ y.book.seen r
  payments : ∀ p, p ∈ x.arrivals → p ∈ y.arrivals

theorem keeps (e : Step g x op y) : Preserves x y := by
  cases e with
  | @reader r ev w localEdge _ =>
    refine ⟨?_,fun _ m => m⟩
    intro j k mem
    simp only [State.forward]
    cases ForwardCredit.delta _ _
    case store value =>
      by_cases same : j = r
      · subst j; simp [ForwardCredit.update,mem]
      · simpa [ForwardCredit.update,same] using mem
    all_goals exact mem
  | @coord p b scan =>
    refine ⟨?_,fun _ m => m⟩
    cases p <;> simp only [ForwardCredit.Scan,ForwardCredit.Poll.action,History.tick] at scan
    all_goals
      split at scan
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp scan
        exact fun _ _ h => h
      · contradiction
  | applyCredit => exact ⟨fun _ _ h => h,fun _ m => List.mem_cons_of_mem _ m⟩
  | _ => exact ⟨fun _ _ h => h,fun _ m => m⟩

theorem keepsMany (steps : Reuse.Trace (Step g) x y xs) : Preserves x y := by
  induction steps with
  | initial => exact ⟨fun _ _ h => h,fun _ m => m⟩
  | append _ e ih =>
    exact ⟨fun r k h => (keeps e).reports r k (ih.reports r k h),
      fun p h => (keeps e).payments p (ih.payments p h)⟩

theorem nowSeen (run : ForwardCredit.Reached g z) :
    z.book.clock ≤ z.now ∧ ∀ r, z.book.cell.reported r ∈ z.book.seen r := by
  induction run with
  | initial => exact ⟨Nat.le_refl _,fun _ => List.mem_singleton_self _⟩
  | @step x y prior move ih =>
    obtain ⟨op,e⟩ := move
    obtain ⟨time,reported⟩ := ih
    cases e with
    | @reader r ev w localEdge _ =>
      simp only [State.forward]
      cases ForwardCredit.delta _ _
      case finish => exact ⟨Nat.max_le.mpr ⟨Nat.le_succ_of_le time,Nat.le_refl _⟩,reported⟩
      case store k =>
        refine ⟨Nat.le_succ_of_le time,?_⟩
        intro j
        by_cases same : j = r
        · subst j; simp [ForwardCredit.update]
        · simpa [ForwardCredit.update,same] using reported j
      all_goals exact ⟨Nat.le_succ_of_le time,reported⟩
    | @coord p b scan =>
      cases p <;> simp only [ForwardCredit.Scan,ForwardCredit.Poll.action,History.tick] at scan
      all_goals
        split at scan
        · obtain ⟨v,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
          refine ⟨by first | exact Nat.le_succ_of_le time | exact Nat.le_succ _,?_⟩
          simp only [Credit.coordinate] at edge
          repeat first | split at edge | contradiction
          all_goals cases edge <;> exact reported
        · contradiction
    | _ => exact ⟨Nat.le_succ_of_le time,reported⟩

structure Past (u : Run a) (d : D) (s : S) (n : Nat) (z : F) : Prop where
  reports : ∀ j, j ≤ n → ∀ r, report u d s r j ∈ z.book.seen r
  payments : ∀ j, j ≤ n → ∃ p ∈ z.arrivals, p.amount = applied u d s j

theorem Past.later (past : Past u d s n x) (keep : Preserves x y) :
    Past u d s n y := by
  refine ⟨fun j le r => keep.reports r _ (past.reports j le r),?_⟩
  intro j le
  obtain ⟨p,mem,eq⟩ := past.payments j le
  exact ⟨p,keep.payments p mem,eq⟩

theorem Past.next (past : Past u d s n x) (keep : Preserves x y)
    (atY : Fields d s (u.state (n+1)) y) (endY : ForwardCredit.Reached (spec a c d s) y) :
    Past u d s (n+1) y := by
  have old := past.later keep
  constructor
  · intro j le r
    by_cases eq : j = n+1
    · subst j
      have known := (nowSeen endY).2 r
      rw [atY.reported (ForwardCredit.invariant (valid a c d s) endY) r] at known
      exact known
    exact old.reports j (by omega) r
  · intro j le
    by_cases eq : j = n+1
    · subst j
      obtain ⟨p,mem,h⟩ := ForwardCredit.freshChoice endY
      exact ⟨p,mem,h.trans atY.applied⟩
    exact old.payments j (by omega)

theorem Past.start (init : u.state 0 = World.initial a) (c d : D) (s : S) :
    Past u d s 0 ((cold a c d).input s) := by
  constructor
  · intro j le r
    obtain rfl : j = 0 := by omega
    rw [report,Run.cut,init]
    exact List.mem_singleton_self _
  · intro j le
    obtain rfl : j = 0 := by omega
    rw [applied,init]
    exact ⟨{},List.mem_singleton_self _,rfl⟩

#assert_proof_axioms keepsMany
#assert_proof_axioms nowSeen
#assert_proof_axioms Past.next
end Q1.Progress.CreditBridge.Lift
