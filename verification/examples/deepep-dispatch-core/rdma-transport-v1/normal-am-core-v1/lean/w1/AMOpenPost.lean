import AMOpenRows

/-! Exact condition for extending arbitrary posting decisions past a
fixed cut into a completed continuation. The original Posting.mature
is only about Ended witnesses, so a wait before this cut can lack a
corresponding deposit on a permanently stalled execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open _root_.W2.Stream (Issue Ended Posting Mode reverse issuedRow endedRow waitingAcross)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 10500000
variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {p : Posting v} {q : Posting w}

def Due (p : Posting v) (n : Nat) :=
  ∀ i : Issue v, ∀ k, i.waiting k → k < n → p.sent i ∧ p.tick i ≤ k

def Includes (same : Viability.PairedSame v w n) (p : Posting v) (q : Posting w) :=
  ∀ i : Issue v, ∀ sent : p.sent i, ∀ early : p.tick i < n,
    let j := i.across same (Nat.lt_of_le_of_lt (p.lower i sent) early)
    q.sent j ∧ q.tick j = p.tick i

def Keeps (same : Viability.PairedSame v w n) (p : Posting v) (q : Posting w) :=
  Includes same p q ∧ Includes (_root_.W2.Stream.reverse same) q p

theorem Due.mode (a : Mode) (v : Pair.Trace B) (n : Nat) : Due (a.policy v) n := by
  intro i k hit _
  cases a with
  | immediate => exact ⟨trivial,Nat.le_of_lt hit.1⟩
  | waited =>
    have sent : (Posting.atWait v).sent i := ⟨k,hit⟩
    exact ⟨sent,Nat.le_of_eq ((_root_.W2.Stream.clockAtWait i sent).2.unique hit.2)⟩

theorem dueOfTarget (same : Viability.PairedSame v w n)
    (cold : w.state 0 = Pair.initial B) (done : w.Finished m)
    (inc : Includes (_root_.W2.Stream.reverse same) q p) : Due p n := by
  intro i k hit early
  have lt := Nat.lt_trans hit.1 early
  let y := row same done i lt
  obtain ⟨t,line⟩ := Output.line cold y.actual
  let e := endedRow y line
  have moved : e.issue.waiting k := waitingAcross same i hit early
  have eq : e.time.wait = k := e.waiting.2.unique moved.2
  have paid := q.mature e
  have bound := Nat.le_trans paid.2 (Nat.le_of_eq eq)
  have kept := inc e.issue paid.1 (Nat.lt_of_le_of_lt bound early)
  exact ⟨kept.1,Nat.le_trans (Nat.le_of_eq kept.2) bound⟩

/-- Reuse every visible tick. For a copied item with no visible
deposit, n is available as a new tick. Later issues post at copy. -/
noncomputable def retryTick (same : Viability.PairedSame v w n) (p : Posting v)
    (j : Issue w) :=
  if lt : j.start < n then
    let i := j.across (_root_.W2.Stream.reverse same) lt
    if p.sent i ∧ p.tick i < n then p.tick i else n
  else j.start

theorem lower (same : Viability.PairedSame v w n) (p : Posting v) (j : Issue w) :
    j.start ≤ retryTick same p j := by
  unfold retryTick
  by_cases lt : j.start < n
  · rw [dite_eq_left lt]
    dsimp only
    split
    next hit => exact p.lower _ hit.1
    exact Nat.le_of_lt lt
  rw [dite_eq_right lt]
  exact Nat.le_refl _

theorem upper (same : Viability.PairedSame v w n) (paid : Due p n) (e : Ended w) :
    retryTick same p e.issue ≤ e.time.wait := by
  unfold retryTick
  by_cases lt : e.issue.start < n
  · rw [dite_eq_left lt]
    dsimp only
    by_cases seen : e.time.wait < n
    · let i := e.issue.across (_root_.W2.Stream.reverse same) lt
      have earlier : i.waiting e.time.wait := waitingAcross (_root_.W2.Stream.reverse same) e.issue e.waiting seen
      have valid := paid i _ earlier seen
      rw [ite_eq_left (show p.sent i ∧ p.tick i < n from
        ⟨valid.1,Nat.lt_of_le_of_lt valid.2 seen⟩)]
      exact valid.2
    have le := Nat.le_of_not_lt seen
    split
    next hit => exact Nat.le_trans (Nat.le_of_lt hit.2) le
    exact le
  rw [dite_eq_right lt]
  exact Nat.le_of_lt e.waiting.1

noncomputable def renew (same : Viability.PairedSame v w n) (paid : Due p n) : Posting w where
  sent _ := True
  tick := retryTick same p
  lower j _ := lower same p j
  mature e := ⟨trivial,upper same paid e⟩

theorem renewed (same : Viability.PairedSame v w n) (paid : Due p n) :
    Keeps same p (renew same paid) := by
  constructor
  · intro i sent early
    have start := Nat.lt_of_le_of_lt (p.lower i sent) early
    let j := i.across same start
    refine ⟨True.intro,?_⟩
    change retryTick same p j = p.tick i
    rw [retryTick,dite_eq_left (show j.start < n from start)]
    exact ite_eq_left (show p.sent i ∧ p.tick i < n from ⟨sent,early⟩)
  intro j _ early
  have lt := Nat.lt_of_le_of_lt (lower same p j) early
  let i := j.across (_root_.W2.Stream.reverse same) lt
  change retryTick same p j < n at early
  change p.sent i ∧ p.tick i = retryTick same p j
  rw [retryTick,dite_eq_left lt] at early ⊢
  change (if p.sent i ∧ p.tick i < n then p.tick i else n) < n at early
  by_cases yes : p.sent i ∧ p.tick i < n
  · exact ⟨yes.1,(ite_eq_left yes).symm⟩
  rw [ite_eq_right yes] at early
  exact (Nat.lt_irrefl _ early).elim

theorem due_iff (same : Viability.PairedSame v w n) (cold : w.state 0 = Pair.initial B)
    (done : w.Finished m) (p : Posting v) :
    Due p n ↔ ∃ q : Posting w, Keeps same p q :=
  ⟨fun paid => ⟨renew same paid,renewed same paid⟩,
    fun ⟨_,kept⟩ => dueOfTarget same cold done kept.2⟩

#assert_proof_axioms Due.mode
#assert_proof_axioms dueOfTarget
#assert_proof_axioms retryTick
#assert_proof_axioms lower
#assert_proof_axioms upper
#assert_proof_axioms renew
#assert_proof_axioms renewed
#assert_proof_axioms due_iff
#print axioms due_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
