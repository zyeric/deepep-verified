import ProgressForwardFair
import ProgressWire

namespace Q1.Progress
open N9.CoordinatorWindow.Projected (activeLane laneSource)

structure World where
  tx : S → Tx
  wire : D → S → Wire
  endp : D → R → Endpoint
  scan : D → Scanner

inductive Word
  | credit (d : D) (s : S)
  | ready (d : D) (s : S)
  | published (d : D) (s : S)
  | nvlHead (d : D) (r : R)
  | nvlTail (d : D) (r : R)
  | report (d : D) (r : R) (s : S)
  | retired (d : D) (r : R)
  deriving DecidableEq, Repr

def Word.value (q : Cut) : Word → Nat
  | .credit d s => (q.link d s).applied
  | .ready d s => (q.link d s).ready
  | .published d s => (q.link d s).published
  | .nvlHead d r => (q.port d r).head
  | .nvlTail d r => (q.port d r).tail
  | .report d r s => (q.port d r).report s
  | .retired d r => (q.port d r).retired.toNat

abbrev Values := Word → L → Nat

def current (q : Cut) : Values := fun w _ => w.value q

inductive Site
  | start (s : S) (t : Nat)
  | mark (s : S) (t : Nat) (d : D)
  | submit (d : D) (s : S)
  | deliver (d : D) (s : S)
  | apply (d : D) (s : S)
  | scan (d : D)
  | run (d : D) (r : R)
  | waitCopy (d : D) (r : R)
  | receive (d : D) (r : R)
  | finishRead (d : D) (r : R)
  | idle
  deriving DecidableEq, Repr

def Site.tx (read : Values) (s : S) : Site → TxOp
  | .start u t => if u = s then .start t (fun d => read (.credit d s) (activeLane d)) else .rest
  | .mark u t d => if u = s then .mark t d else .rest
  | _ => .rest

def Site.wire (read : Values) (d : D) (s : S) : Site → WireOp
  | .submit e u => if e = d ∧ u = s then .submit (read (.ready d s) 0) else .rest
  | .deliver e u => if e = d ∧ u = s then .deliver else .rest
  | .apply e u => if e = d ∧ u = s then .apply else .rest
  | _ => .rest

def Site.port (read : Values) (d : D) (r : R) : Site → PortOp
  | .run e u => if e = d ∧ u = r then
      .run (read (.nvlHead d r) 0) (fun s => read (.published d s) (activeLane s)) else .rest
  | .waitCopy e u => if e = d ∧ u = r then .waitCopy else .rest
  | .receive e u => if e = d ∧ u = r then .receive (read (.nvlTail d r) 0) else .rest
  | .finishRead e u => if e = d ∧ u = r then .finishRead else .rest
  | _ => .rest

def scanRead (read : Values) (d : D) : ScanRead where
  flag l r := decide (read (.retired d r) l ≠ 0)
  head l r := read (.report d r (laneSource l)) l

theorem scanCurrent (q : Cut) (d) : scanRead (current q) d = latest (q.port d) := by
  simp [scanRead,current,Word.value,latest]

namespace World

def initial (a : Input) : World :=
  ⟨fun _ => {},fun _ _ => {},Endpoint.start a,fun _ => {}⟩

def heads (x : World) (s : S) (d : D) := (x.wire d s).applied
def tails (x : World) (d : D) (s : S) := (x.wire d s).published
def ready (x : World) (d : D) (s : S) := ((x.tx s).lane d).board.ready
def ports (x : World) (d : D) (r : R) := (x.endp d r).port

def cut (x : World) (a : Input) : Cut where
  joined s := (x.tx s).joined a s
  link d s := ⟨x.ready d s,(x.wire d s).sent,x.tails d s,(x.scan d).issued s,x.heads s d⟩
  port := x.ports
  exited d := (x.scan d).exited

/-- A single attempt is dispatched to exactly one site. The reverse
queue records a new cumulative endpoint in the same transition as the
scan's successful issue. Delivery is a different site. -/
def advance (x : World) (a : Input) (k : Site) (read : Values) : World :=
  let nextScan := fun d => if k = .scan d then
    (x.scan d).tick (x.ports d) (scanRead read d) else x.scan d
  { tx := fun s => (x.tx s).attempt a s (x.heads s) (k.tx read s)
    endp := fun d r => (x.endp d r).tick a d r (x.tails d) (k.port read d r)
    scan := nextScan
    wire := fun d s =>
      let network := (x.wire d s).attempt (a.total d s) (x.ready d s) (k.wire read d s)
      network.credit ((x.scan d).issued s) ((nextScan d).issued s) }

structure Sound (x : World) (a : Input) : Prop where
  tx : ∀ s, (x.tx s).Sound a s (x.heads s)
  wire : ∀ d s, (x.wire d s).Sound (a.total d s) (x.ready d s) ((x.scan d).issued s)
  endp : ∀ d r, (x.endp d r).Sound a d r (x.tails d)
  scan : ∀ d, (x.scan d).Sound (x.ports d) (a.total d)

variable {x y : World} {a : Input}

theorem Sound.cold (a : Input) : (initial a).Sound a :=
  ⟨fun _ => Tx.Sound.initial _ _ _,fun _ _ => Wire.initial _,
   fun _ _ => Endpoint.Sound.initial _ _ _ _,fun _ => Scanner.Sound.initial _ _
    (fun _ => rfl) (fun _ _ => rfl)⟩

theorem Sound.issued (v : x.Sound a) (d r s) : (x.scan d).issued s ≤ (x.ports d r).report s :=
  ((v.scan d).columns s).headBound r

theorem Sound.project (v : x.Sound a) : Valid a (x.cut a) :=
  ⟨fun d s => ⟨(v.tx s).bound d,(v.tx s).reserved d,(v.wire d s).bound,
     (v.wire d s).data.bound,(v.wire d s).grants.bound⟩,
   fun d r => (v.endp d r).bounds,v.issued,fun d r s => (v.endp d r).bound s,
   fun s h => (v.tx s).complete h,fun d => (v.scan d).stopped⟩

theorem Sound.tailBound (v : x.Sound a) (d s) : x.tails d s ≤ a.total d s :=
  Nat.le_trans (v.wire d s).data.bound (Nat.le_trans (v.wire d s).bound ((v.tx s).bound d))

theorem Sound.credit (v : x.Sound a) (s d) : x.heads s d ≤ ((x.tx s).lane d).board.ready :=
  Nat.le_trans (v.wire d s).grants.bound <| Nat.le_trans (v.issued d 0 s) <|
    Nat.le_trans ((v.endp d 0).bound s) <| Nat.le_trans (v.wire d s).data.bound (v.wire d s).bound

structure Move (a : Input) (x y : World) : Prop where
  sound : y.Sound a
  grows : Grows (x.cut a) (y.cut a)
  jobs : ∀ s, (x.tx s).Grows (y.tx s)

/-- Local proofs only read the old state. A concurrent reader or sender
never needs a future value for an induction hypothesis. -/
theorem Sound.step (v : x.Sound a) (k : Site) (read : Values) :
    Move a x (x.advance a k read) := by
  let z := x.advance a k read
  have send (s) : (z.tx s).Sound a s (x.heads s) ∧ (x.tx s).Grows (z.tx s) :=
    (v.tx s).step (v.credit s) (k.tx read s)
  have owners (d r) :
      (z.endp d r).Sound a d r (x.tails d) ∧ (x.ports d r).Grows (z.ports d r) :=
    (v.endp d r).step (v.tailBound d) (k.port read d r)
  have scan (d) :
      (z.scan d).Sound (x.ports d) (a.total d) ∧ (x.scan d).Grows (z.scan d) := by
    change (if k = .scan d then (x.scan d).tick (x.ports d) (scanRead read d) else x.scan d).Sound
      (x.ports d) (a.total d) ∧ (x.scan d).Grows _
    by_cases h : k = .scan d
    · simpa [z,advance,h] using (v.scan d).step (scanRead read d)
    · simpa [z,advance,h] using And.intro (v.scan d) (Scanner.Grows.refl (x.scan d))
  have wire (d s) :
      (z.wire d s).Sound (a.total d s) (z.ready d s) ((z.scan d).issued s) ∧
        (x.wire d s).Grows (z.wire d s) := by
    obtain ⟨valid,g⟩ := (v.wire d s).step (k.wire read d s)
    refine ⟨valid.credit ((send s).2.lane d).ready ((scan d).2.issued s),?_⟩
    constructor
    · simpa only [z,advance,Wire.sent_credit] using g.sent
    · simpa only [z,advance,Wire.pub_credit] using g.published
    · simpa only [z,advance,Wire.applied_credit] using g.applied
  have tx (s) := (send s).1.grant (next := z.heads s) (fun d => (wire d s).2.applied)
  have endp (d r) := (owners d r).1.advance (next := z.tails d) (fun s => (wire d s).2.published)
  have next (d) : (z.scan d).Sound (z.ports d) (a.total d) :=
    (scan d).1.advance (fun r => (owners d r).2)
      (fun r s => (reached_invariant' (endp d r) s))
      (fun r h => ((endp d r).bounds.ended h).2.2)
  exact ⟨⟨tx,fun d s => (wire d s).1,endp,next⟩,
    ⟨fun s => (send s).2.joined,fun d s => ⟨((send s).2.lane d).ready,
      (wire d s).2.sent,(wire d s).2.published,(scan d).2.issued s,(wire d s).2.applied⟩,
      fun d r => (owners d r).2,fun d => (scan d).2.exited⟩,fun s => (send s).2⟩
where
  reached_invariant' {ep : Endpoint} {d r t} (ok : ep.Sound a d r t) (s : S) :
      ep.port.report s ≤ a.total d s :=
    Nat.le_trans ((N9.ForwarderBatch.reached_invariant ok.reached).headBound s)
      (Nat.le_of_eq (a.size d r s))

#assert_proof_axioms Sound.project
#assert_proof_axioms Sound.step
end World
end Q1.Progress
