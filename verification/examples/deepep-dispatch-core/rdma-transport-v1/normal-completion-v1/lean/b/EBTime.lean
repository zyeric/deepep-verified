import O1Cursor
import ChainTime

/-! Use one global native attempt index as the logical clock. The
forwarder cannot issue a second copy, even to a different source,
while the preceding full-wait is still outstanding. -/
namespace Q1.Progress.Output.Evening.Time
open CommVerify.DeepEP.Normal
open N9.ForwarderBatch (State Step Inputs)
open ForwardCredit (View view)
open Extra.Fifo (Cross once)
open scoped Classical

variable {a : Input} {u : Run a} {d : D} {r : R} {s t : S} {q j i k l m p : Nat}

private theorem quiet {cfg : Inputs} {x y : State} {slot : Nat}
    (edge : Step cfg x (.copyToNvl s q slot) y) (t : S) :
    (view t x).copied = (view t x).safe := by
  cases edge with
  | @copy b phase _ => by_cases same : t = b.source <;> simp [view,phase,View.copied,same]

theorem separated (first : Copy u d r s q j i) (wait : Cross (closed u d r s) k q)
    (second : Copy u d r t p m l) (lt : j < m) : k < l := by
  have before : i < l := crosses (issuedMono u d r) first.output (by rw [second.index];exact lt)
  have same : chose u d r s l = closed u d r s l := quiet (u.emitted second.event) s
  apply crosses (monotone u d r s).2.2 wait
  rw [← same]
  exact Nat.lt_of_lt_of_le first.input.2 ((monotone u d r s).2.1 (i+1) l before)

noncomputable def tickOf (f : Nat → Nat) (q : Nat) :=
  if h : ∃ i, Cross f i q then h.choose else 0

theorem exactTick {f : Nat → Nat} (h : Increasing f) (hit : Cross f i q) :
    tickOf f q = i := by
  have yes : ∃ l, Cross f l q := ⟨i,hit⟩
  rw [tickOf,dite_eq_left yes]
  exact once h yes.choose_spec hit

/-- Addresses never selected have no service claim. The hit mask
guards all consumers of serve in the channel memory interface. -/
noncomputable def clock (u : Run a) (d : D) (b : Chain.Channel) : b.Clock where
  serve r s q _ := tickOf (chose u d r s) q
  last r j :=
    let x := b.selectedAt r j
    tickOf (chose u d r x.1) x.2
  done r j :=
    let x := b.selectedAt r j
    tickOf (closed u d r x.1) x.2

theorem marks {b : Chain.Channel} {z : (b.queue r).I}
    (sel : b.selectedAt r z = (s,q)) (hit : Copy u d r s q j i)
    (wait : Cross (closed u d r s) k q) :
    let x := b.selectedAt r z
    let tm := clock u d b
    (∀ byte, tm.serve r x.1 x.2 byte = i) ∧ tm.last r z = i ∧ tm.done r z = k := by
  dsimp only [clock]
  rw [sel]
  exact ⟨fun _ => exactTick (monotone u d r s).2.1 hit.input,
    exactTick (monotone u d r s).2.1 hit.input,exactTick (monotone u d r s).2.2 wait⟩

#assert_proof_axioms separated
#assert_proof_axioms marks
#print axioms separated
end Q1.Progress.Output.Evening.Time
