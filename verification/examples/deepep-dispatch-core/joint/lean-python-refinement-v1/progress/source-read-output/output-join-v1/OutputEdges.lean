import OutputWire

namespace N9.Handoff.Output
open CommVerify.EventGraph CommVerify.Completion

abbrev Event := Nat × Loc
abbrev Graph := Program Event (Nat × Loc) Nat
abbrev Obs := Execution Event Nat

-- The event generation is part of the record's identity. A wait
-- submitted before the producer's record may bind a different generation.
structure Fence where
  id : Nat
  generation : Nat
  deriving DecidableEq

inductive Route (x : Obs) (finish start : Event) : Prop where
  | stream (next : x.cause finish start)
  | event (record wait : Event) (post seen : Fence)
      (before : x.cause finish record)
      (matched : post = seen)
      (api : post = seen → x.cause record wait)
      (after : x.cause wait start)
  | host (returned : Event)
      (sync : x.cause finish returned)
      (thenSubmit : x.cause returned start)

theorem Route.ordered {g : Graph} {x : Obs} (legal : Consistent g x)
    {finish start : Event} (trace : Route x finish start) : x.cause finish start := by
  cases trace with
  | stream next => exact next
  | event _ _ _ _ before matched api after =>
    exact legal.causeTrans before (legal.causeTrans (api matched) after)
  | host _ sync next => exact legal.causeTrans sync next

-- One diagram per dispatch → observer pair. A warp has one output issuer
-- for both bulk groups of all its rows, but generic writers may differ.
structure Ports where
  write : Nat → Loc → Event
  read : Nat → Loc → Event
  writer : Nat → Loc → Nat
  issuer : Nat → Nat
  commit : Nat → Loc → Event
  wait : Nat → Event
  exit : Nat → Event
  finish : Event
  start : Event
  consumed : Event

-- Full waits are per issuer, with N=0. The hardware law names only a
-- committed group's destination write and its wait. It says nothing about
-- observer reads, allocation order, event matching or returned values.
structure WaitZero (g : Graph) (x : Obs) (p : Ports) (pos : Nat) (l : Loc) : Prop where
  owner : p.writer pos l = p.issuer pos
  committed : g.programOrder (p.commit pos l) (p.wait (p.issuer pos))
  leaves : g.programOrder (p.wait (p.issuer pos)) (p.exit (p.issuer pos))
  completion : ∀ issuer, p.writer pos l = issuer →
    g.programOrder (p.commit pos l) (p.wait issuer) →
    x.cause (p.write pos l) (p.wait issuer)

-- An unresolved extra obligation only on the source-read-wait branch.
-- An assumption of drain at kernel end does not synchronize a peer
-- polling a flag in the same or another still-running kernel.
def Drain (mode : WaitMode) (g : Graph) (x : Obs) (p : Ports) (j : Nat) (l : Loc) :=
  match mode with
  | .full => WaitZero g x p j l
  | .read => x.cause (p.write j l) p.finish

structure Store (mode : WaitMode) (g : Graph) (x : Obs) (p : Ports)
    (pos : Nat) (l : Loc) : Prop where
  kernel : x.cause (p.exit (p.writer pos l)) p.finish
  async : bulk l = true → Drain mode g x p pos l
  generic : bulk l = false → g.programOrder (p.write pos l) (p.exit (p.writer pos l))

theorem Store.before {g : Graph} {x : Obs} {p : Ports} {mode : WaitMode}
    {pos : Nat} {l : Loc} (legal : Consistent g x) (st : Store mode g x p pos l) :
    x.cause (p.write pos l) p.finish := by
  cases b : bulk l with
  | false => exact legal.causeTrans (legal.programOrderCausal (st.generic b)) st.kernel
  | true =>
    cases mode with
    | read => exact st.async b
    | full =>
      have h : WaitZero g x p pos l := st.async b
      have pre := h.completion _ h.owner h.committed
      have endThread := st.kernel
      rw [h.owner] at endThread
      exact legal.causeTrans pre (legal.causeTrans (legal.programOrderCausal h.leaves) endThread)

#assert_proof_axioms Store.before
#assert_proof_axioms Route.ordered
end N9.Handoff.Output
