import BEvents
import F2Joint

/-! Use A's original observable port and row transition theorems directly
on B's world. This makes no assertion that a ForwardCredit.State exists.
In particular, no attempt is made to choose a payment for an old read. -/
namespace Q1.Progress.Native
open ForwardCredit (Key Supplied InWindow localBounds view fields)
open N9.ForwarderBatch (Event)
variable {a : Input} {x y : World} {o : Attempt} {d : D} {r : R} {s : S} {e : Event}

theorem supply (hx : World.Reach a x) (hit : emit a x o d r = some e) (s) :
    Supplied s (x.tails d s) e := by
  cases e <;> simp only [Supplied] <;> try trivial
  rename_i source value
  cases value with
  | none => trivial
  | some v =>
    intro eq
    subst source
    exact (supplied hx hit).2

theorem transition (hx : World.Reach a x) (edge : World.tick a o x = some y)
    (hit : emit a x o d r = some e) (s) :
    ForwardCredit.Change (a.cfg d r) s (view s (x.endp d r).owner) e
      (view s (y.endp d r).owner) :=
  ForwardCredit.project (a.formed d r) ((World.valid hx).endp d r).reached (step hx edge hit).1 s

theorem loaded (hx : World.Reach a x) (d r s) :
    InWindow s (x.tails d s) (x.endp d r).owner :=
  ⟨((World.valid hx).endp d r).within s, ((World.valid hx).endp d r).bound s⟩

theorem chain (hx : World.Reach a x) (d r s) :
    let p := view s (x.endp d r).owner
    (x.wire d s).applied ≤ (x.scan d).issued s ∧
      (x.scan d).issued s ≤ (x.ports d r).report s ∧
      (x.ports d r).report s ≤ p.safe ∧ p.safe ≤ p.inspected ∧
      p.inspected ≤ x.tails d s ∧ x.tails d s ≤ (x.wire d s).sent ∧
      (x.wire d s).sent ≤ x.ready d s ∧ x.ready d s ≤ a.total d s ∧
      x.ready d s ≤ (x.wire d s).applied + 4 := by
  have ok := World.valid hx
  obtain ⟨reported,inspected,post⟩ := localBounds (ok.endp d r).reached (loaded hx d r s)
  rw [(fields _ _).1] at reported
  have links := ok.project.links d s
  exact ⟨links.landed,ok.issued d r s,reported,inspected,post,links.visible,
    links.submitted,links.readyBound,links.reserved⟩

/-- Call, allocation and device are tags. This does not assert a physical layout. -/
def column (a : Input) (x : World) (k : Key) : ForwardCredit.Port 8 :=
  let d := k.domain
  let s := k.source
  ⟨k,a.total d s,x.ready d s,(x.wire d s).sent,x.tails d s,
    (fun r => (x.ports d r).report s),(fun r => (view s (x.endp d r).owner).safe),
    (fun r => (x.ports d r).retired),(x.scan d).exited,(x.scan d).issued s,(x.wire d s).applied⟩

theorem safe (hx : World.Reach a x) (k : Key) :
    (column a x k).Safe 4 := by
  let d := k.domain
  let s := k.source
  have v := (World.valid hx).project
  have wire := v.links d s
  refine ⟨wire.reserved,⟨wire.visible,wire.submitted,wire.readyBound⟩,wire.landed,?_,?_,v.stopped d⟩
  · intro r
    obtain ⟨_,paid,done,seen,posted,_⟩ := chain hx d r s
    exact ⟨paid,done,Nat.le_trans seen posted⟩
  · intro r endAt
    have h : (x.ports d r).report s = a.total d s := ((v.owners d r).ended endAt).2.2 s
    obtain ⟨_,_,done,seen,posted,_⟩ := chain hx d r s
    have full := (World.valid hx).tailBound d s
    exact ⟨h,Nat.le_antisymm (Nat.le_trans seen (Nat.le_trans posted full))
      (Nat.le_trans (Nat.le_of_eq h.symm) done)⟩

theorem ports {b : Launch} (v : Pair.Trace b) (j : Nat) (k : Key) :
    (column (b.slice k.channel) (v.state j k.channel) k).Safe 4 :=
  safe ((v.channel k.channel).reached j) k

theorem safeHistory {h : List Attempt} (run : Prefix a h x) :
    ∀ k : Key, (column a x k).Safe 4 := safe (reached run)

#assert_proof_axioms supply
#assert_proof_axioms transition
#assert_proof_axioms safe
#assert_proof_axioms chain
#assert_proof_axioms ports
#assert_proof_axioms safeHistory
end Q1.Progress.Native
