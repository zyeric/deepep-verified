import W2CutPrefix

/-! Time.tickOf searches an entire trace. Before completion, expose only
crossings seen by this cut. none distinguishes a pending event from a
real tick at zero. No choice of a successful continuation is needed. -/
namespace Q1.Progress.Output.Dispatch.W2Cut
open CommVerify.DeepEP.Normal
open Q1.Progress.Output.Evening
open Extra.Fifo (Cross)
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000

variable {f g : Nat → Nat} {q i n m : Nat}

def finiteTick (f : Nat → Nat) (q : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 => if f k ≤ q ∧ q < f (k+1) then some k else finiteTick f q k

theorem tick_iff (mono : Increasing f) :
    finiteTick f q n = some i ↔ i < n ∧ Cross f i q := by
  induction n with
  | zero => simp [finiteTick]
  | succ k ih =>
    rw [finiteTick]
    split
    · rename_i hit
      have crossK : Cross f k q := hit
      constructor
      · intro eq
        obtain rfl := Option.some.inj eq
        exact ⟨Nat.lt_succ_self _,crossK⟩
      · exact fun pair => congrArg some (Extra.Fifo.once mono crossK pair.2)
    rename_i hit
    rw [ih]
    constructor
    · exact fun pair => ⟨Nat.lt_succ_of_lt pair.1,pair.2⟩
    · rintro ⟨le,cross⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with before|rfl
      · exact ⟨before,cross⟩
      · exact False.elim (hit cross)

theorem tick_absent (mono : Increasing f) (init : f 0 = 0) :
    finiteTick f q n = none ↔ f n ≤ q := by
  constructor
  · intro missing
    apply Nat.le_of_not_gt
    intro seen
    obtain ⟨i,lt,cross⟩ := Extra.Fifo.find init seen
    have someTick := (tick_iff mono).mpr ⟨lt,cross⟩
    rw [missing] at someTick
    contradiction
  · intro high
    cases eq : finiteTick f q n with
    | none => rfl
    | some i =>
      obtain ⟨lt,cross⟩ := (tick_iff mono).mp eq
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (mono (i+1) n lt) high) cross.2)

theorem tick_local (same : ∀ k, k ≤ n → f k = g k) :
    finiteTick f q n = finiteTick g q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finiteTick,finiteTick,same k (Nat.le_succ k),same (k+1) (Nat.le_refl _),
      ih (fun i hi => same i (Nat.le_succ_of_le hi))]

theorem tick_persists (mono : Increasing f) (le : n ≤ m)
    (hit : finiteTick f q n = some i) :
    finiteTick f q m = some i ∧ Time.tickOf f q = i := by
  obtain ⟨before,cross⟩ := (tick_iff mono).mp hit
  exact ⟨(tick_iff mono).mpr ⟨Nat.lt_of_lt_of_le before le,cross⟩,Time.exactTick mono cross⟩

variable {a : Q1.Progress.Input} {u z : Run a} {d : D} {r : R} {s : S} {j : Nat}

/-- Two arbitrary continuations of the same prefix, including the case
that one continuation is permanently stalled. -/
theorem tick_other (same : CreditBridge.Lift.Same u z n) (get : World → Nat)
    (q : Nat) :
    finiteTick (fun k => get (u.state k)) q n = finiteTick (fun k => get (z.state k)) q n :=
  tick_local fun _ h => congrArg get (same.state h)

/-- The decision tick (including a skip) and the safety tick (skip or
wait) are distinct counters. A clock for serving data is claimed only
for a hit, as witnessed by Copy below. -/
theorem partialClocks (same : CreditBridge.Lift.Same u z n) (d : D) (r : R) (s : S)
    (q j : Nat) :
    finiteTick (seen u d r s) q n = finiteTick (seen z d r s) q n ∧
    finiteTick (chose u d r s) q n = finiteTick (chose z d r s) q n ∧
    finiteTick (closed u d r s) q n = finiteTick (closed z d r s) q n ∧
    finiteTick (issued u d r) j n = finiteTick (issued z d r) j n ∧
    finiteTick (posted u d r) j n = finiteTick (posted z d r) j n ∧
    finiteTick (taken u d r) j n = finiteTick (taken z d r) j n := by
  refine ⟨tick_local ?_,tick_local ?_,tick_local ?_,tick_local ?_,tick_local ?_,tick_local ?_⟩
  all_goals intro k hk
  · simp only [seen,Run.owner,same.state hk]
  · simp only [chose,Run.owner,same.state hk]
  · simp only [closed,Run.owner,same.state hk]
  · simp only [issued,Run.owner,same.state hk]
  · simp only [posted,Run.owner,same.state hk]
  · simp only [taken,same.state hk]

theorem issuedAtCut (a : Chain.Channel) (copy : Copy u d r s q j i) (lt : i < n) :
    finiteTick (chose u d r s) q n = some i ∧
    finiteTick (issued u d r) j n = some i ∧
    ∀ b, (Time.clock u d a).serve r s q b = i :=
  ⟨(tick_iff (monotone u d r s).2.1).mpr ⟨lt,copy.input⟩,
    (tick_iff (issuedMono u d r)).mpr ⟨lt,copy.output⟩,
    fun _ => Time.exactTick (monotone u d r s).2.1 copy.input⟩

variable {B : Launch} {v : Pair.Trace B} {e : Item} {t : Clocks}

theorem atLine (row : Line v d r n e t) :
    let c := v.channel e.point.channel
    finiteTick (seen c d r e.source) e.ticket n = some t.inspect ∧
    finiteTick (chose c d r e.source) e.ticket n = some t.copy ∧
    finiteTick (closed c d r e.source) e.ticket n = some t.wait ∧
    finiteTick (issued c d r) e.point.index n = some t.copy ∧
    finiteTick (posted c d r) e.point.index n = some t.publish ∧
    finiteTick (taken c d r) e.point.index n = some t.finish := by
  let c := v.channel e.point.channel
  obtain ⟨a,b,f⟩ := monotone c d r e.source
  have order := row.path.order
  have lt := row.ended
  exact ⟨(tick_iff a).mpr ⟨by omega,row.path.inspected⟩,
    (tick_iff b).mpr ⟨by omega,row.path.copy.input⟩,
    (tick_iff f).mpr ⟨by omega,row.path.waitCross⟩,
    (tick_iff (issuedMono c d r)).mpr ⟨by omega,row.path.copy.output⟩,
    (tick_iff (postedMono c d r)).mpr ⟨by omega,row.path.publish⟩,
    (tick_iff (takenMono c d r)).mpr ⟨lt,row.path.finish⟩⟩

#assert_proof_axioms tick_iff
#assert_proof_axioms tick_absent
#assert_proof_axioms tick_local
#assert_proof_axioms tick_persists
#assert_proof_axioms tick_other
#assert_proof_axioms partialClocks
#assert_proof_axioms issuedAtCut
#assert_proof_axioms atLine
#print axioms atLine
end Q1.Progress.Output.Dispatch.W2Cut
