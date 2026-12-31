import O1Schedule

namespace Q1.Progress.Output.All

structure Readout where
  d : Nat
  r : Nat
  tail : Nat
  done : Nat
  entries : List (List Nat)
  deriving Lean.ToJson

def readout (B : Launch) (c d : D) (r : R) (x : Observed) : Readout :=
  let snap := x.queue d r
  let t := (snap.state.endp d r).window.done
  let rows := (List.range t).map fun j =>
    match snap.read B d r ⟨c,j⟩ with
    | none => []
    | some e => [j,e.clock,e.source.val,e.ticket,e.token,(e.key B).2,e.row B d r,
      e.ticket%4,e.ticket/4,j%4,j/4]
  ⟨d.val,r.val,(snap.state.endp d r).window.tail,t,rows⟩

structure Report where
  ticks : Nat
  channel : Nat
  complete : Bool
  checks : Nat
  skips : Nat
  copies : Nat
  waits : Nat
  reports : Nat
  announces : Nat
  sampledPolls : Nat
  queues : List Readout
  deriving Lean.ToJson

def report (B : Launch) (c : D) (n : Nat) : Report :=
  let x := evaluate B c n
  let a := B.slice c
  let count (p : N9.ForwarderBatch.Event → Bool) := x.trace.countP (fun e => p e.event)
  { ticks := n
    channel := c.val
    complete := (x.queue 0 0).ready a
    checks := count (fun | .inspect .. => true | _ => false)
    skips := count (fun | .skip .. => true | _ => false)
    copies := count (fun | .copyToNvl .. => true | _ => false)
    waits := count (fun | .fullWait .. => true | _ => false)
    reports := count (fun | .batchStore .. => true | _ => false)
    announces := count (fun | .publishNvl .. => true | _ => false)
    sampledPolls := count (fun | .pollSource _ (some _) => true | _ => false)
    queues := (List.finRange 2).flatMap fun d => (List.finRange 8).map (fun r => readout B c d r x) }

theorem report_ok {B : Launch} {v : Pair.Trace B} {n : Nat}
    (cold : v.state 0 = Pair.initial B) (seq : UsesTurns v)
    (complete : ∀ c, (report B c n).complete = true) : Done v n ∧ ∀ d r, Result v d r n :=
  final cold seq complete

theorem read_ok {B : Launch} {v : Pair.Trace B} {n : Nat} (cold : v.state 0 = Pair.initial B)
    (seq : UsesTurns v) (d r) (p : Point) (e : Item) :
    ((evaluate B p.channel n).queue d r).read B d r p = some e ↔
    Actual v d r n e ∧ e.point = p := by
  rw [snapshot cold seq]
  exact observedRead cold _ _ _ _ _

#assert_proof_axioms report_ok
#assert_proof_axioms read_ok
end Q1.Progress.Output.All
