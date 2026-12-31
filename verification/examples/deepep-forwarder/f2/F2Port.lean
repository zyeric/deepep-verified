import F2Control

/-! Projection onto one (domain, channel, source) progress column.
The raw machine separates installation and release of a contiguous
ticket. Its field `State.ready` counts releases. At a transport cut
this is the submitted prefix. The maximal contiguous ready prefix is
computed from the actual bitmap, and can be strictly larger. -/
namespace ForwardCredit
open CommVerify CommVerify.Readers

variable {n : Nat} {g : Spec n} {s t : State n} {op : Action n} {i : Nat}

def longest (g : Spec n) (s : State n) : Nat :=
  (List.range g.count).findIdx (fun i => !s.installed i)

theorem readyIff :
    i < longest g s ↔ i < g.count ∧ ∀ j, j ≤ i → s.installed j = true := by
  simp [longest,List.lt_findIdx_iff]

theorem readyBound (inv : Invariant g s) :
    s.ready ≤ longest g s ∧ longest g s ≤ g.count ∧ longest g s ≤ s.applied + g.cap := by
  have bound : longest g s ≤ g.count := by
    simpa only [longest,List.length_range] using
      (List.findIdx_le_length (xs:=List.range g.count) (p:=fun i => !s.installed i))
  refine ⟨?_,bound,?_⟩
  · apply Nat.le_of_not_gt
    intro short
    have all := (readyIff (g:=g) (s:=s) (i:=longest g s)).mpr
      ⟨Nat.lt_of_lt_of_le short inv.total,
        fun j h => inv.continuous _ (Nat.lt_of_le_of_lt h short)⟩
    exact Nat.lt_irrefl _ all
  · apply Nat.le_of_not_gt
    intro high
    have all := (readyIff.mp high).2
    exact Nat.lt_irrefl _ (inv.physical _ (all _ (Nat.le_refl _))).2

theorem hole (left : longest g s < g.count) : s.installed (longest g s) = false := by
  apply Bool.eq_false_iff.mpr
  intro here
  apply Nat.lt_irrefl (longest g s)
  refine readyIff.mpr ⟨left,?_⟩
  intro j le
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · exact (readyIff.mp lt).2 _ (Nat.le_refl _)
  exact here

theorem readyMono (edge : Step g s op t) : longest g s ≤ longest g t := by
  apply List.findIdx_le_findIdx
  intro x _ h
  cases edge with
  | @land w i _ _ _ =>
    by_cases eq : x = i
    · simp [eq] at h
    simpa [eq] using h
  | _ => exact h

theorem reportValue {cfg : N9.ForwarderBatch.Inputs} {u : N9.ForwarderBatch.State}
    (run : N9.ForwarderBatch.Reached cfg u) (src : N9.ForwarderBatch.Source) :
    u.reportValue src = u.rdmaHead src := by
  rw [N9.ForwarderBatch.State.reportValue,(N9.ForwarderBatch.reached_invariant run).stores]
  split
  · simp_all [N9.ForwarderBatch.source_initialization.2.1]
  · rfl

private theorem stopAt {h : History.State n} {now : Nat} {p : Poll n} {u : History.State n}
    (scan : Scan g h now p u) (stop : u.cell.stopped = true) :
    u.cell.cursor = n ∧ u.cell.sample = none := by
  have iff {obs : Observation} {c : Credit n}
      (edge : h.cell.coordinate .minimum g.chunk obs = some c) (stopped : c.stopped = true) :
      c.cursor = n ∧ c.sample = none := by
    cases obs <;> simp only [Credit.coordinate] at edge
    all_goals repeat first | split at edge | contradiction
    all_goals cases edge <;> simp only at stopped ⊢ <;> first | contradiction | exact ⟨(by omega), by assumption⟩
  cases p <;> simp only [Scan,Poll.action,History.tick] at scan
  all_goals
    split at scan
    · obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp scan
      exact iff ok stop
    · contradiction

theorem exitReaders (valid : Valid g) (run : Reached g s) (stop : s.book.cell.stopped = true) :
    ∀ r, s.book.cell.retired r = true := by
  have empty : s.book.cell.cursor = n ∧ s.book.cell.sample = none := by
    induction run with
    | initial => contradiction
    | @step a b _ edge ih =>
      obtain ⟨act,edge⟩ := edge
      cases edge with
      | @reader j e u _ _ =>
        simp only [State.forward] at stop ⊢
        cases eq : delta _ _ <;> rw [eq] at stop <;> exact ih stop
      | coord scan => exact stopAt scan stop
      | _ => exact ih stop
  intro r
  exact (invariant valid run).sound.emptyScan empty.2 r (by rw [empty.1]; exact r.isLt)

structure Port (n : Nat) where
  key : Key
  total : Nat
  ready : Nat
  sent : Nat
  published : Nat
  report : Fin n → Nat
  complete : Fin n → Nat
  retired : Fin n → Bool
  exited : Bool
  issued : Nat
  applied : Nat

def port (g : Spec n) (s : State n) : Port n :=
  ⟨g.key,g.count,longest g s,s.ready,s.published,
    fun r => (s.lane r).reportValue g.key.source, fun r => (s.atRow g r).safe,
    fun r => (s.lane r).retiredBit,s.book.cell.stopped,s.issued,s.applied⟩

structure Port.Safe (p : Port n) (cap : Nat) : Prop where
  space : p.ready ≤ p.applied + cap
  order : p.published ≤ p.sent ∧ p.sent ≤ p.ready ∧ p.ready ≤ p.total
  backward : p.applied ≤ p.issued
  rows : ∀ r, p.issued ≤ p.report r ∧ p.report r ≤ p.complete r ∧ p.complete r ≤ p.published
  retired : ∀ r, p.retired r = true → p.report r = p.total ∧ p.complete r = p.total
  exited : p.exited = true → ∀ r, p.retired r = true

theorem projectPort (valid : Valid g) (run : Reached g s) : (port g s).Safe g.cap := by
  have inv := invariant valid run
  have h := control valid run
  have same (r : Fin n) : (port g s).report r = s.book.cell.reported r :=
    (reportValue (inv.localRun r) _).trans (h.stored r).symm
  have bit (r : Fin n) : s.book.cell.retired r = (port g s).retired r :=
    (inv.aligned r).retired.trans (fields _ _).2.1
  obtain ⟨le,upper,capacity⟩ := readyBound inv
  refine ⟨capacity,⟨h.posted,le,upper⟩,h.applied,?_,?_,fun stop r =>
    (bit r).symm.trans (exitReaders valid run stop r)⟩
  · intro r
    rw [same]
    exact ⟨h.issued r,Nat.le_trans (h.reported r) (Nat.le_of_eq (h.safe r)),
      Nat.le_trans (Nat.le_of_eq (h.safe r).symm) (Nat.le_trans (h.inspected r) (h.supplied r))⟩
  · intro r yes
    obtain ⟨reported,done⟩ := h.retired r ((bit r).trans yes)
    exact ⟨(same r).trans reported,(h.safe r).symm.trans done⟩

#assert_proof_axioms readyIff
#assert_proof_axioms readyBound
#assert_proof_axioms hole
#assert_proof_axioms readyMono
#assert_proof_axioms exitReaders
#assert_proof_axioms projectPort
end ForwardCredit
