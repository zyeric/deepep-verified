import AHWeight

/-! A reverse provenance invariant. The book and arrivals contain
only report values and applied endpoints reached on the B clock. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

structure FixedLog (x y : F) : Prop where
  seen : y.book.seen = x.book.seen
  current : y.book.cell.reported = x.book.cell.reported
  payments : y.arrivals = x.arrivals
  applied : y.applied = x.applied

structure LogEdge (x y : F) (n : Nat) : Prop where
  quiet : n = 0 → FixedLog x y
  seen : ∀ r k, k ∈ y.book.seen r → k ∈ x.book.seen r ∨ k = y.book.cell.reported r
  payments : ∀ p ∈ y.arrivals, p ∈ x.arrivals ∨ p.amount = y.applied

theorem FixedLog.edge (h : FixedLog x y) (n : Nat) : LogEdge x y n := by
  refine ⟨fun _ => h,?_,?_⟩
  · intro r k mem; rw [h.seen] at mem; exact .inl mem
  intro p mem; rw [h.payments] at mem; exact .inl mem

theorem LogEdge.compose (h : LogEdge x y n) (t : LogEdge y z' k) (small : n + k ≤ 1) :
    LogEdge x z' (n+k) := by
  by_cases zero : n = 0
  · have prev := h.quiet zero
    refine ⟨?_,?_,?_⟩
    · intro eq
      have last := t.quiet (by omega)
      exact ⟨last.seen.trans prev.seen,last.current.trans prev.current,
        last.payments.trans prev.payments,last.applied.trans prev.applied⟩
    · intro r c mem; rw [←prev.seen]; exact t.seen r c mem
    intro p mem; rw [←prev.payments]; exact t.payments p mem
  have last := t.quiet (by omega)
  refine ⟨by omega,?_,?_⟩
  · intro r c mem
    rw [last.seen] at mem; rw [last.current]
    exact h.seen r c mem
  intro p mem
  rw [last.payments] at mem; rw [last.applied]
  exact h.payments p mem

theorem scanLog {p : ForwardCredit.Poll 8} {b : Book}
    (scan : ForwardCredit.Scan g x.book x.now p b) :
    FixedLog x {x with book := b,now := x.now+1} := by
  cases p <;> simp only [ForwardCredit.Scan,ForwardCredit.Poll.action,History.tick] at scan
  all_goals
    split at scan
    · obtain ⟨v,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
      simp only [Credit.coordinate] at edge
      repeat first | split at edge | contradiction
      all_goals cases edge <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · contradiction

theorem edgeLog (e : Step g x op y) : LogEdge x y (weight (tag op)) := by
  cases e with
  | @reader r ev v step _ =>
    simp only [State.forward]
    cases ForwardCredit.delta _ _
    case store k =>
      refine ⟨by intro h; contradiction,?_,fun _ mem => .inl mem⟩
      intro j l mem
      by_cases eq : j = r
      · subst j
        simp only [ForwardCredit.update,CommVerify.Completion.bind_same,List.mem_cons] at mem ⊢
        exact mem.symm
      · simp only [ForwardCredit.update,CommVerify.Completion.bind,eq,↓reduceIte] at mem
        exact .inl mem
    all_goals apply FixedLog.edge; exact ⟨rfl,rfl,rfl,rfl⟩
  | @coord p b scan => exact (scanLog scan).edge _
  | @applyCredit i _ _ =>
    refine ⟨by intro h; contradiction,fun _ _ mem => .inl mem,?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr rfl
    · exact .inl old
  | _ => apply FixedLog.edge; exact ⟨rfl,rfl,rfl,rfl⟩

theorem logSegment (path : Prefix (link a c d) (a.policy d) v fs)
    (steps : Segment a c d v t xs) (small : weight (labels s xs) ≤ 1) :
    LogEdge (v.input s) (t.input s) (weight (labels s xs)) := by
  induction steps with
  | initial => apply FixedLog.edge; exact ⟨rfl,rfl,rfl,rfl⟩
  | @append p q old act prior edge ih =>
    have equation : weight (labels s (old ++ [⟨p,act,q⟩])) =
        weight (labels s old) + weight (tag (joint act s)) := by
      rw [labels,List.flatMap_append,List.flatMap_singleton,weightAppend]
      cases act <;> rfl
    rw [equation] at small ⊢
    have partialLog := ih (by omega)
    have last := (ForwardCredit.Joint.split (InFlight.Product.project (concat path prior) s).1
      (ForwardCredit.Pipeline.forward edge)).2 s
    exact partialLog.compose (edgeLog last) small

structure Only (u : Run a) (d : D) (s : S) (n : Nat) (x : F) : Prop where
  reports : ∀ r k, k ∈ x.book.seen r → ∃ i, i ≤ n ∧ report u d s r i = k
  payments : ∀ p ∈ x.arrivals, ∃ i, i ≤ n ∧ applied u d s i = p.amount

theorem Coupled.only (h : Coupled u c d n t fs) (s : S) : Only u d s n (t.input s) := by
  induction h with
  | initial init =>
    constructor
    · intro r k mem
      obtain rfl : k = 0 := List.mem_singleton.mp mem
      exact ⟨0,Nat.le_refl _,by rw [report,Run.cut,init]; rfl⟩
    · intro p mem
      obtain rfl : p = ({} : Payment) := List.mem_singleton.mp mem
      exact ⟨0,Nat.le_refl _,by rw [applied,init]; rfl⟩
  | @more i p f q xs old steps here tagged ih =>
    have bound : weight (labels s xs) ≤ 1 := by rw [tagged]; exact one _ _ _ _
    have log := logSegment old.path steps bound
    have inv := ForwardCredit.invariant (valid a c d s)
      (InFlight.Product.project (concat old.path steps) s).2.reachable
    constructor
    · intro r l mem
      rcases log.seen r l mem with earlier | current
      · obtain ⟨j,le,eq⟩ := ih.reports r l earlier
        exact ⟨j,by omega,eq⟩
      · exact ⟨i+1,Nat.le_refl _,((here.sources s).reported inv r).symm.trans current.symm⟩
    · intro pay mem
      rcases log.payments pay mem with earlier | current
      · obtain ⟨j,le,eq⟩ := ih.payments pay earlier
        exact ⟨j,by omega,eq⟩
      · exact ⟨i+1,Nat.le_refl _,(here.sources s).applied.symm.trans current.symm⟩

#assert_proof_axioms logSegment
#assert_proof_axioms Coupled.only
end Q1.Progress.CreditBridge.Lift
