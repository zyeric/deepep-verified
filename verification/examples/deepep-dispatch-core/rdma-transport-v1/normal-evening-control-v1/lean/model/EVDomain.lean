import VPair

/-! Finite occurrence and cut queries on the original Q1 control trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireLog

structure StepView where
  choice : Choice
  before : World
  after : World

namespace StepView

def channel (x : StepView) : D := x.choice.channel

def site (x : StepView) : Site := x.choice.offer.site

def asked (x : StepView) (B : Launch) (l : L) : Option Word :=
  x.before.asks (B.slice x.channel) l x.site

/-- A lane with no request contributes no read, even if the scheduler supplied a sample. -/
def read (x : StepView) (B : Launch) (l : L) : Option (Word × Nat) :=
  (x.asked B l).map fun w => (w, x.before.values (B.slice x.channel) x.choice.offer w l)

def waiting (x : StepView) (B : Launch) : Prop :=
  x.before.waiting (B.slice x.channel) x.site

def stutters (x : StepView) : Prop := x.after = x.before

def FailedCAS (x : StepView) (B : Launch) (s : S) (t : Nat) (d : D) : Prop :=
  x.site = .mark s t d ∧ x.waiting B ∧
    ∃ holder, ((x.before.tx s).lane d).held = some holder ∧
      holder ≠ (B.slice x.channel).ticket d s t

theorem read_iff (x : StepView) (B : Launch) (l : L) (w : Word) (value : Nat) :
    x.read B l = some (w, value) ↔
      x.asked B l = some w ∧
        x.before.values (B.slice x.channel) x.choice.offer w l = value := by
  cases eq : x.asked B l with
  | none => simp [read, eq]
  | some actual =>
    constructor
    · intro hit
      have same : (actual, x.before.values (B.slice x.channel) x.choice.offer actual l) =
          (w, value) := by simpa [read, eq] using hit
      obtain ⟨rfl, data⟩ := Prod.mk.inj same
      exact ⟨rfl, data⟩
    · rintro ⟨name, data⟩
      have same := Option.some.inj name
      subst w
      simp [read, eq, data]

theorem noRead_iff (x : StepView) (B : Launch) (l : L) :
    x.read B l = none ↔ x.asked B l = none := by
  cases eq : x.asked B l <;> simp [read, eq]

end StepView

variable {B : Launch} {v w : Pair.Trace B} {k n : Nat}

def stepView (v : Pair.Trace B) (i : Nat) : StepView :=
  let o := v.offer i
  ⟨o, v.state i o.channel, v.state (i + 1) o.channel⟩

def stepAt (v : Pair.Trace B) (i : Fin n) : StepView := stepView v i.val

theorem stepView_advances (v : Pair.Trace B) (i : Nat) :
    let x := stepView v i
    x.after = x.before.advance (B.slice x.channel) x.site
      (x.before.values (B.slice x.channel) x.choice.offer) := by
  let c := (v.offer i).channel
  have projected := (v.channel c).next i
  have choice : (v.offer i).atChannel c = (v.offer i).offer := by simp [Choice.atChannel, c]
  change v.state (i + 1) c = (v.state i c).advance (B.slice c)
      ((v.offer i).atChannel c).site
      ((v.state i c).values (B.slice c) ((v.offer i).atChannel c)) at projected
  rw [choice] at projected
  exact projected

theorem stepAt_restrict (v : Pair.Trace B) (le : k ≤ n) (j : Fin k) :
    stepAt v (Fin.castLE le j) = stepAt v j := rfl

theorem stateAcross (same : Viability.PairedSame v w n) (le : k ≤ n) :
    v.state k = w.state k :=
  funext fun c => (same.channel c).state le

theorem stepAt_across (same : Viability.PairedSame v w n) (j : Fin n) :
    stepAt v j = stepAt w j := by
  change StepView.mk (v.offer j.val) (v.state j.val (v.offer j.val).channel)
      (v.state (j.val + 1) (v.offer j.val).channel) =
    StepView.mk (w.offer j.val) (w.state j.val (w.offer j.val).channel)
      (w.state (j.val + 1) (w.offer j.val).channel)
  rw [same.2 j.val j.isLt, stateAcross same (Nat.le_of_lt j.isLt),
    stateAcross same (Nat.succ_le_of_lt j.isLt)]

theorem stutters_iff (v : Pair.Trace B) (i : Nat) :
    (stepView v i).stutters ↔ v.state (i + 1) = v.state i := by
  change v.state (i + 1) (v.offer i).channel = v.state i (v.offer i).channel ↔ _
  constructor
  · intro selected
    funext c
    by_cases here : (v.offer i).channel = c
    · subst c
      exact selected
    · exact Pair.isolated (v.step i) c here
  · intro same
    exact congrFun same (v.offer i).channel

private theorem tx_failedCAS {a : Input} {x : Tx} {s : S} {t holder : Nat} {d : D}
    (head : D → Nat) (route : t ∈ a.tokens d s) (packed : x.packed t = true)
    (openTicket : ¬ (x.lane d).board.covers (a.ticket d s t))
    (held : (x.lane d).held = some holder) (other : holder ≠ a.ticket d s t) :
    x.attempt a s head (.mark t d) = x := by
  have unchanged : (x.lane d).mark (a.ticket d s t) = x.lane d := by
    simp [Lane.mark, openTicket, held, other]
  have lanes : (fun e => if e = d then (x.lane d).mark (a.ticket d s t) else x.lane e) = x.lane := by
    funext e
    by_cases eq : e = d
    · subst e
      simpa using unchanged
    · simp [eq]
  simp only [Tx.attempt, ite_eq_left (And.intro route packed), lanes]

theorem failedCAS_stutters (v : Pair.Trace B) (i : Nat) (s : S) (t : Nat) (d : D)
    (lost : (stepView v i).FailedCAS B s t d) : (stepView v i).stutters := by
  let x := stepView v i
  let a := B.slice x.channel
  obtain ⟨here, ready, holder, held, other⟩ := lost
  change x.site = .mark s t d at here
  change x.before.waiting a x.site at ready
  rw [here] at ready
  change t ∈ a.tokens d s ∧ (x.before.tx s).packed t = true ∧
    ¬ ((x.before.tx s).lane d).board.covers (a.ticket d s t) at ready
  let read := x.before.values a x.choice.offer
  have tx : (fun e => (x.before.tx e).attempt a e (x.before.heads e)
      ((Site.mark s t d).tx read e)) = x.before.tx := by
    funext e
    by_cases same : s = e
    · subst e
      simpa [Site.tx] using
        tx_failedCAS (x.before.heads s) ready.1 ready.2.1 ready.2.2 held other
    · simp [Site.tx, same, Tx.attempt]
  change x.after = x.before
  have step : x.after = x.before.advance a x.site read := stepView_advances v i
  rw [step, here]
  unfold World.advance
  dsimp only
  rw [tx]
  simp [Site.port, Endpoint.tick, Site.wire, Wire.attempt, Wire.credit]

/-- Pending sender data and reverse credit contain actual absolute endpoints.
    The forwarder retains its pending batch; the receiver retains its acquired prefix. -/
structure CutView where
  counters : D → Cut
  data : D → D → S → List Nat
  grants : D → D → S → List Nat
  forwardCopy : D → D → R → Option N9.ForwarderBatch.Batch
  receiverCopy : D → D → R → Option Nat
  nvlLocalTail : D → D → R → Nat
  holder : D → D → S → Option Nat

private def forwardBatch (x : Endpoint) : Option N9.ForwarderBatch.Batch :=
  match x.owner.phase with
  | .waitCopy b => some b
  | _ => none

def cutView (B : Launch) (x : Pair.State) : CutView where
  counters c := (x c).cut (B.slice c)
  data c d s := ((x c).wire d s).data
  grants c d s := ((x c).wire d s).grants
  forwardCopy c d r := forwardBatch ((x c).endp d r)
  receiverCopy c d r := ((x c).endp d r).copying
  nvlLocalTail c d r := ((x c).endp d r).owner.nvlTail
  holder c d s := (((x c).tx s).lane d).held

def cutAt (v : Pair.Trace B) (k : Nat) : CutView := cutView B (v.state k)

namespace CutView

/-- Published RDMA tickets still protected by returned credit's lower bound. -/
def RdmaUnreclaimed (x : CutView) (c d : D) (s : S) (q : Nat) : Prop :=
  let link := (x.counters c).link d s
  link.applied ≤ q ∧ q < link.published

/-- Finished NVL reads whose slots are still awaiting credited reuse. -/
def NvlUnreclaimed (x : CutView) (c d : D) (r : R) (j : Nat) : Prop :=
  let port := (x.counters c).port d r
  port.head ≤ j ∧ j < port.done

/-- All occupied NVL positions, including those whose tail is still private. -/
def NvlReserved (x : CutView) (c d : D) (r : R) (j : Nat) : Prop :=
  ((x.counters c).port d r).head ≤ j ∧ j < x.nvlLocalTail c d r

end CutView

/-- The reservation need not belong to the contiguous ready/published prefix. -/
def RdmaReserved (B : Launch) (x : Pair.State) (c d : D) (s : S) (t : Nat) : Prop :=
  let a := B.slice c
  t ∈ a.tokens d s ∧ ((x c).tx s).packed t = true ∧
    ((x c).wire d s).applied ≤ a.ticket d s t

theorem cutAt_across (same : Viability.PairedSame v w n) (le : k ≤ n) :
    cutAt v k = cutAt w k :=
  congrArg (cutView B) (stateAcross same le)

theorem rdmaReserved_across (same : Viability.PairedSame v w n) (le : k ≤ n)
    (c d : D) (s : S) (t : Nat) :
    RdmaReserved B (v.state k) c d s t ↔ RdmaReserved B (w.state k) c d s t := by
  rw [stateAcross same le]

theorem prefixAcross (same : Viability.PairedSame v w n) (le : k ≤ n) :
    cutAt v k = cutAt w k ∧ ∀ j : Fin k, stepAt v j = stepAt w j := by
  refine ⟨cutAt_across same le, ?_⟩
  intro j
  exact (stepAt_restrict v le j).symm.trans
    ((stepAt_across same (Fin.castLE le j)).trans (stepAt_restrict w le j))

private theorem inbox_pending_iff {first last : Nat} {xs : List Nat}
    (ordered : Inbox first xs last) : xs ≠ [] ↔ first < last := by
  constructor
  · intro pending
    cases ordered with
    | nil => exact (pending rfl).elim
    | cons lt rest => exact Nat.lt_of_lt_of_le lt rest.bound
  · intro lag
    obtain ⟨_, _, shape, _⟩ := ordered.available lag
    simp [shape]

theorem data_pending_iff (v : Pair.Trace B) (k : Nat) (c d : D) (s : S) :
    let x := cutAt v k
    x.data c d s ≠ [] ↔ ((x.counters c).link d s).published < ((x.counters c).link d s).sent :=
  inbox_pending_iff (((v.channel c).sound k).wire d s).data

theorem credit_pending_iff (v : Pair.Trace B) (k : Nat) (c d : D) (s : S) :
    let x := cutAt v k
    x.grants c d s ≠ [] ↔ ((x.counters c).link d s).applied < ((x.counters c).link d s).issued :=
  inbox_pending_iff (((v.channel c).sound k).wire d s).grants

theorem forwardCopy_waiting_iff (v : Pair.Trace B) (k : Nat) (c d : D) (r : R) :
    ((cutAt v k).forwardCopy c d r).isSome = true ↔
      (v.state k c).waiting (B.slice c) (.waitCopy d r) := by
  change (forwardBatch ((v.state k c).endp d r)).isSome = true ↔
    Forward.waiting (((v.state k c).endp d r).owner) = true
  cases phase : ((v.state k c).endp d r).owner.phase <;> simp [forwardBatch, Forward.waiting, phase]

theorem receiverCopy_bounds (v : Pair.Trace B) (k : Nat) (c d : D) (r : R) (count : Nat)
    (pending : (cutAt v k).receiverCopy c d r = some count) :
    let port := ((cutAt v k).counters c).port d r
    port.done < count ∧ count ≤ port.tail :=
  (((v.channel c).sound k).endp d r).receipt count pending

theorem wire_drained (v : Pair.Trace B) (k : Nat) (c d : D) (s : S)
    (done : Complete (B.slice c) ((cutAt v k).counters c)) :
    (cutAt v k).data c d s = [] ∧ (cutAt v k).grants c d s = [] ∧
      (cutAt v k).holder c d s = none :=
  World.drained ((v.channel c).sound k) done d s

#assert_proof_axioms StepView.read_iff
#assert_proof_axioms StepView.noRead_iff
#assert_proof_axioms stepView_advances
#assert_proof_axioms stepAt_restrict
#assert_proof_axioms stateAcross
#assert_proof_axioms stepAt_across
#assert_proof_axioms stutters_iff
#assert_proof_axioms tx_failedCAS
#assert_proof_axioms failedCAS_stutters
#assert_proof_axioms cutAt_across
#assert_proof_axioms rdmaReserved_across
#assert_proof_axioms prefixAcross
#assert_proof_axioms inbox_pending_iff
#assert_proof_axioms data_pending_iff
#assert_proof_axioms credit_pending_iff
#assert_proof_axioms forwardCopy_waiting_iff
#assert_proof_axioms receiverCopy_bounds
#assert_proof_axioms wire_drained
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireLog
