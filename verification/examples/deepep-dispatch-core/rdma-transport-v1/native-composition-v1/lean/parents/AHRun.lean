import AHJoined

/-! Map a genuine forwarder instruction to one synchronized product
edge. RDMA and NVL loads have separate supply premises. Both derive
from the actual endpoint state and sampled operand of that instruction. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

open N9.ForwarderBatch (Event reached_invariant)
open ForwardCredit (Supplied)
variable {x y : World} {r j : R} {p : Endpoint} {pub : S → Nat}
  {h : Nat} {o' : S → Nat} {op : PortOp} {e : Event}


theorem loaded (ok : p.Sound a d r pub) (h : Nat) (o : S → Nat) (s : S) :
    Supplied s (pub s) (p.action a d r pub h o) := by
  unfold Endpoint.action Forward.action
  cases p.owner.phase <;> dsimp only
  case poll =>
    unfold Forward.poll
    split
    · intro same
      rw [same]
      exact Nat.max_le.mpr ⟨ok.within s,Nat.min_le_right _ _⟩
    · trivial
  all_goals first | trivial | split <;> trivial

theorem loadedPeer (a : Input) (d : D) (p : Endpoint) (pub : S → Nat)
    (h : Nat) (o : S → Nat) (r : R) :
    ForwardCredit.Peer.Supply r p.window (.reader r (p.action a d r pub h o)) := by
  unfold Endpoint.action Forward.action
  cases p.owner.phase <;> dsimp only
  case nvlRoom =>
    split
    · trivial
    · exact fun _ => Nat.min_le_right _ _
  case poll =>
    unfold Forward.poll
    split <;> trivial
  all_goals first | trivial | split <;> trivial

theorem announce (ok : p.Sound a d r pub) (h : Nat) (o : S → Nat) :
    ForwardCredit.Peer.Announce r (a.policy d r) p.window (.reader r (p.action a d r pub h o)) =
      (p.go a d r pub h o).window := by
  unfold Endpoint.action Forward.action Endpoint.go Endpoint.write
  cases p.owner.phase <;> dsimp only <;> simp only [reduceCtorEq,↓reduceIte]
  case publish => simp [ForwardCredit.Peer.Announce,ok.equal]
  case poll =>
    unfold Forward.poll
    split <;> rfl
  all_goals first | rfl | split <;> rfl

theorem otherSupply (ne : j ≠ r) (w : N9.Batching.Ring) (e : Event) :
    ForwardCredit.Peer.Supply j w (.reader r e) := by
  cases e <;> simp [ForwardCredit.Peer.Supply,Ne.symm ne]

theorem otherRing (ne : j ≠ r) (p : N9.Batching.Policy) (w : N9.Batching.Ring) (e : Event) :
    ForwardCredit.Peer.Announce j p w (.reader r e) = w := by
  cases e <;> simp [ForwardCredit.Peer.Announce,Ne.symm ne]

abbrev pre (x y : World) := {y with endp := x.endp}

theorem Fields.nextLane (cols : Fields d s (pre x y) z)
    (stay : ∀ j, j ≠ r → y.endp d j = x.endp d j) (c : D) :
    Fields d s y (z.forward (spec a c d s) r (y.endp d r).owner) := by
  refine ⟨?_,cols.bits,cols.sent,cols.published,cols.applied,cols.cache,?_,?_⟩
  · intro j
    by_cases eq : j = r
    · subst j; simp [State.forward]
    rw [stay j eq]
    simp only [State.forward,CommVerify.Completion.bind,eq,↓reduceIte]
    exact cols.lane j
  · simp only [State.forward]
    cases ForwardCredit.delta _ _ <;>
      exact ⟨cols.scanner.issued,cols.scanner.cursor,cols.scanner.waiting,cols.scanner.sample,
        cols.scanner.exit⟩
  · simp only [State.forward]
    cases ForwardCredit.delta _ _ <;> exact cols.queue

def Shared (a : Input) (c d : D) (v : P) (y : World) (k : List Tag) :=
  ∃ t xs, Segment a c d v t xs ∧ Snapshot d y t ∧ ∀ s, labels s xs = k

theorem forwardRow (cut : Snapshot d (pre x y) v) (ok : x.Sound a)
    (stay : ∀ j, j ≠ r → y.endp d j = x.endp d j)
    (go : y.endp d r = (x.endp d r).go a d r (x.tails d) h o')
    (pubSame : ∀ j, (y.wire d j).published = (x.wire d j).published)
    (live : (x.endp d r).owner.phase ≠ .retired) (c : D) :
    Shared a c d v y [.row r ((x.endp d r).action a d r (x.tails d) h o')] := by
  let e := (x.endp d r).action a d r (x.tails d) h o'
  have ep := ok.endp d r
  have edge : N9.ForwarderBatch.Step ((link a c d).lane r) ((v.input 0).lane r) e
      (y.endp d r).owner := by
    rw [(cut.sources 0).lane,go]
    exact (ep.emits (ok.tailBound d) live h o').1
  have load (s : S) : Supplied s (v.input s).published e := by
    rw [(cut.sources s).published]
    have eq : (pre x y).tails d = x.tails d := by
      funext j
      change (y.wire d j).published = (x.wire d j).published
      exact pubSame j
    change Supplied s ((pre x y).tails d s) e
    rw [eq]
    exact loaded ep h o' s
  have peer (j : R) : ForwardCredit.Peer.Supply j (v.output j) (.reader r e) := by
    by_cases eq : j = r
    · subst j; rw [cut.outputs]; exact loadedPeer a d _ _ h o' r
    exact otherSupply eq _ e
  have step := Act.senders (p := a.policy d) (s := v)
    (ForwardCredit.Joint.Act.row (d := link a c d) (r := r) edge load) peer
  refine ⟨_,_,Reuse.Trace.initial.append step,⟨fun s => (cut.sources s).nextLane stay c,?_⟩,?_⟩
  · intro j
    change ForwardCredit.Peer.Announce j (a.policy d j) (v.output j) (.reader r e) = _
    rw [cut.outputs]
    by_cases eq : j = r
    · subst j; rw [go]; exact announce ep h o'
    rw [otherRing eq,stay j eq]
  · intro s
    simp [labels,tags,tag,e]

#assert_proof_axioms forwardRow
end Q1.Progress.CreditBridge.Lift
