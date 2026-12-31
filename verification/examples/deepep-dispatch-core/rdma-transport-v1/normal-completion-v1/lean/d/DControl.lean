import DLayoutRows
import O1Forward

/-! Time on the two different rings. Each channel is a concrete walk,
with an accepted control tape using the run's own grants. The stamp
projection is total on RDMA tickets, including skip-only visits. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {c d : D}
  {s : S} {r : R} {e : Item} {x : Clocks} {ch : D → Chain.Channel}

def Stamped (v : Pair.Trace B) (n : Nat) (d c : D) (a : Chain.Channel) :=
  ∀ s q, q < (B.slice c).total d s →
    ∃ y : Port.Packet v c d s n q, a.tx s q = y.tx ∧ ∀ r, a.rx r s q = y.rx r

theorem stamps (w : Port.Sheet v c d n) (walk : R → Chain.Walk) :
    Stamped v n d c (Port.channel w walk) := by
  intro s q lt
  let i : Port.Index B c d s := ⟨q,by rwa [Port.count]⟩
  exact ⟨w s i,Port.outAt w walk i,Port.visitAt w walk i⟩

/-- The placement, identity and clock facts still owed by any run-to-channel
provider. `stops` distinguishes traces that agree on every selected key. -/
structure Ledger (v : Pair.Trace B) (n : Nat) (d : D) (ch : D → Chain.Channel) : Prop where
  layout : DLayout.Channels B d ch
  votes : DLayout.Logged v n d ch
  ring : ∀ c, (ch c).capacity = 4 ∧ (ch c).chunk = 2 ∧ ∀ r, ((ch c).queue r).capacity = 4
  stamps : ∀ c, Stamped v n d c (ch c)
  accepted : ∀ c s, ∃ ops, (ch c).accepted s ops (Port.grants v c d s n)
  stops : ∀ c r i j, i < n → Extra.Fifo.Cross (taken (v.channel c) d r) i j →
    ((ch c).queue r).stop j = taken (v.channel c) d r (i+1)

structure Timetable (v : Pair.Trace B) (n : Nat) (d : D) (ch : D → Chain.Channel)
    (r : R) (e : Item) (x : Clocks) : Prop where
  line : Line v d r n e x
  tx : ((ch e.point.channel).tx e.source e.ticket).admit = x.pack
  postedAt : ((ch e.point.channel).tx e.source e.ticket).posted = x.land
  visit : ((ch e.point.channel).rx r e.source e.ticket).inspect = x.inspect
  paid : x.wait < ((ch e.point.channel).rx r e.source e.ticket).report
  retired : ((ch e.point.channel).rx r e.source e.ticket).report < n
  batch : ((ch e.point.channel).queue r).stop e.point.index =
    taken (v.channel e.point.channel) d r (x.finish+1)
  read : Start (v.channel e.point.channel) d r x.read
    (((ch e.point.channel).queue r).stop e.point.index)
  generation : e.ticket / (ch e.point.channel).capacity = e.ticket / 4 ∧
    e.point.index / ((ch e.point.channel).queue r).capacity = e.point.index / 4

theorem Ledger.times (h : Ledger v n d ch) (row : Line v d r n e x) :
    Timetable v n d ch r e x := by
  obtain ⟨y,send,rx⟩ := h.stamps _ _ _ row.path.copy.range
  obtain ⟨_,tx,_,_,_,land,visit,_,paid,retired⟩ := Port.coincide row y
  have stop := h.stops _ _ _ _ row.ended row.path.finish
  refine ⟨row,?_,?_,?_,?_,?_,stop,?_,?_⟩
  · rw [send,tx]
  · rw [send,land]
  · rw [rx r,visit]
  · rw [rx r]; exact paid
  · rw [rx r]; exact retired
  · rw [stop]; exact row.path.receive
  · rw [(h.ring _).1,(h.ring _).2.2]; exact ⟨rfl,rfl⟩

/-- A single forwarder cannot start the next copy with an outstanding
wait, even when the next row belongs to a different RDMA source. -/
theorem closedBefore {a : Input} {u : Run a} {i q j : Nat}
    (h : Copy u d r s q j i) (t : S) : chose u d r t i = closed u d r t i := by
  have aux {x y : N9.ForwarderBatch.State} {slot : Nat}
      (step : N9.ForwarderBatch.Step (a.cfg d r) x (.copyToNvl s q slot) y) :
      (ForwardCredit.view t x).copied = (ForwardCredit.view t x).safe := by
    cases step with
    | copy phase _ =>
      simp [ForwardCredit.view,ForwardCredit.View.copied,phase]
      split <;> simp
  exact aux (u.emitted h.event)

theorem waitBefore {a : Input} {u : Run a} {i q j b k p l f : Nat} {t : S}
    {q' j' i' : Nat} (left : Path u d r s q j b i k p l f)
    (right : Copy u d r t q' j' i') (lt : j < j') : k < i' := by
  have step := crosses (issuedMono u d r) left.copy.output (Nat.lt_of_lt_of_eq lt right.index.symm)
  apply crosses (monotone u d r s).2.2 left.waitCross
  rw [← closedBefore right]
  exact Nat.lt_of_lt_of_le left.copy.input.2 ((monotone u d r s).2.1 _ _ step)

#assert_proof_axioms stamps
#assert_proof_axioms Ledger.times
#assert_proof_axioms waitBefore
#print axioms Ledger.times
#print axioms waitBefore
end Q1.Progress.Output.Dispatch
