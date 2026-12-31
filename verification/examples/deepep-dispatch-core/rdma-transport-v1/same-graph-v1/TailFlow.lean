import Frontier
import CommVerify.ProxySnapshot

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open CommVerify.EventGraph

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

-- The two sides of a matching full-mask rendezvous are different events
-- when the source and destination lanes differ.
structure Crossing (p : Program E A Nat) (e : Execution E Nat) (a b : E) : Prop where
  sites : ∃ i j, p.programOrder a i ∧ (i = j ∨ e.cause i j) ∧ p.programOrder j b

theorem Crossing.ordered {a b : E} (c : Crossing p e a b) (h : Consistent p e) :
    e.cause a b := by
  obtain ⟨i,j,l,bridge,r⟩ := c.sites
  apply h.causeTrans (h.programOrderCausal l)
  rcases bridge with rfl | sync
  · exact h.programOrderCausal r
  · exact h.causeTrans sync (h.programOrderCausal r)

-- Local counterpart of Staged.toLoad. The local branch never performs
-- a peer copy. Its observed contiguous prefix must cover the packed q.
open SenderRelay
structure LocalReady (p : Program E A Nat) (e : Execution E Nat)
    (q : Nat) (store load : E) where
  packed : Nat → E
  handover : Crossing p e store (packed q)
  cut : Cut E
  prior : CommVerify.Reachable (Step p e packed) {} cut
  enter : E
  take : Takes p e cut enter
  done : p.programOrder (packed cut.window.ready) enter
  next : DeepEPSenderWindow.Window
  advance : DeepEPSenderWindow.report 32 cut.window cut.window.ready = some next
  out : E
  held : p.programOrder enter out
  value : p.writeValue out = next.ready
  pair : Pair p e out load
  issued : q < e.readValue load

theorem LocalReady.before {q : Nat} {store load : E}
    (l : LocalReady p e q store load) (h : Consistent p e) : e.cause store load := by
  have inside := l.issued
  rw [h.valueAgreement l.pair.read,l.pair.rf,l.value] at inside
  have lower := recorded h (history h l.prior) l.take l.done l.advance (.inl inside)
  exact h.causeTrans (l.handover.ordered h)
    (h.causeTrans lower (h.causeTrans (h.programOrderCausal l.held) (l.pair.link h)))

-- A peer store returns through the synchronous copy's warp barrier.
-- In the local path the producer crosses to the bitmap owner and the
-- coordinator transfers its leader's observation to the red issuer.
inductive Landing (p : Program E A Nat) (e : Execution E Nat) (q : Nat)
    (store signal : E) : Prop where
  | put (joined : Crossing p e store signal)
  | bypass (sample : E) (window : LocalReady p e q store sample)
      (pass : Crossing p e sample signal)

theorem Landing.ordered {q : Nat} {w a : E} (l : Landing p e q w a)
    (h : Consistent p e) : e.cause w a := by
  cases l with
  | put joined => exact joined.ordered h
  | bypass _ window transfer => exact h.causeTrans (window.before h) (transfer.ordered h)

#assert_proof_axioms LocalReady.before
#assert_proof_axioms Landing.ordered

def limit (n i : Nat) := min (2*i+2) n

-- Absolute, non-wrapping tickets. A positive read is an actual acquire
-- (possibly from an earlier iteration). Signals project the resulting
-- cumulative values of the peer shim's aligned red.release.sys.u64.
structure Tail (n : Nat) (p : Program E A Nat) where
  cell : A
  signal : Nat → E
  poll : Peer → Nat → E
  small : n < 2147483648
  writers : ∀ w, p.access w = .write → p.address w = cell →
    p.writeValue w = 0 ∨ ∃ i, 2*i < n ∧ w = signal i ∧ p.writeValue w = limit n i
  published : ∀ i, 2*i < n → p.release (signal i)
  serial : ∀ i j, i < j → 2*j < n → p.programOrder (signal i) (signal j)
  read : ∀ r q, q < n → p.access (poll r q) = .read ∧ p.address (poll r q) = cell ∧
    p.acquire (poll r q)
  scope : ∀ r q i, q < n → 2*i < n → p.scopeCompatible (signal i) (poll r q)

namespace Tail
variable (t : Tail n p)

def passes (e : Execution E Nat) (r : Peer) (q : Nat) :=
  q < e.readValue (t.poll r q) % 4294967296

theorem identify (h : Consistent p e) (r : Peer) (q : Nat) (inRange : q < n)
    (ok : t.passes e r q) :
    ∃ i, 2*i < n ∧ q / 2 ≤ i ∧ e.readsFrom (t.poll r q) = t.signal i ∧
      e.readValue (t.poll r q) = limit n i ∧ e.cause (t.signal i) (t.poll r q) := by
  obtain ⟨rd,addr,acq⟩ := t.read r q inRange
  have val := h.valueAgreement rd
  unfold passes at ok
  rcases t.writers _ (h.rfIsWrite rd) ((h.rfSameAddress rd).trans addr) with init | ⟨i,hi,rf,v⟩
  · rw [val,init] at ok; omega
  have bounded := t.small
  have raw := val.trans v
  rw [raw, Nat.mod_eq_of_lt (show limit n i < 4294967296 by unfold limit; omega)] at ok
  have sync := h.directSyncCausal rd (rf.symm ▸ t.published i hi) acq
    (rf.symm ▸ t.scope r q i inRange hi)
  rw [rf] at sync
  exact ⟨i,hi,by unfold limit at ok; omega,rf,raw,sync⟩

theorem ordered (h : Consistent p e) (r : Peer) (q : Nat) (inRange : q < n)
    (ok : t.passes e r q) : e.cause (t.signal (q/2)) (t.poll r q) := by
  obtain ⟨i,hi,prior,_,_,sync⟩ := t.identify h r q inRange ok
  rcases Nat.lt_or_eq_of_le prior with lt | eq
  · exact h.causeTrans (h.programOrderCausal (t.serial _ _ lt hi)) sync
  · rwa [eq]

end Tail

#assert_proof_axioms Crossing.ordered
#assert_proof_axioms Tail.identify
#assert_proof_axioms Tail.ordered
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
