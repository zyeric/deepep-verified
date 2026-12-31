import Prehead
import DeepEPSenderWindow

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
open CommVerify.EventGraph

namespace SenderRelay
open DeepEPSenderWindow

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}

/-- Same-cell, CTA-scope handoff. At the lock we project the release write
of the exchange and the read of the successful acquire CAS. Mapping an RMW
history to those projections (including actual reads-from) is external. -/
structure Pair (p : Program E A Nat) (e : Execution E Nat) (out inp : E) : Prop where
  read : p.access inp = .read
  rf : e.readsFrom inp = out
  release : p.release out
  acquire : p.acquire inp
  scope : p.scopeCompatible out inp

theorem Pair.link {out inp : E} (s : Pair p e out inp) (h : Consistent p e) :
    e.cause out inp := by
  have edge := h.directSyncCausal s.read (s.rf.symm ▸ s.release) s.acquire
    (s.rf.symm ▸ s.scope)
  rw [s.rf] at edge
  exact edge

/-- One destination, one epoch and one channel, in successful lock order. -/
structure Cut (E : Type) where
  window : DeepEPSenderWindow.Window := {}
  unlock : Option E := none

def Takes (p : Program E A Nat) (e : Execution E Nat) (s : Cut E) (enter : E) :=
  ∀ u, s.unlock = some u → Pair p e u enter

/-- internode.cu:590–611. The slot constraint is supplied from the
four-slot admission invariant at insertion. An extra lock cycle without
a report preserves the window but must not skip an unlock. -/
inductive Step (p : Program E A Nat) (e : Execution E Nat) (packed : Nat → E) :
    Cut E → Cut E → Prop where
  | retry {s enter leave} : Takes p e s enter → p.programOrder enter leave →
      Step p e packed s ⟨s.window, some leave⟩
  | record {s enter leave q w} : Takes p e s enter → p.programOrder enter leave →
      p.programOrder (packed q) enter → q < s.window.ready + 4 →
      report 32 s.window q = some w → Step p e packed s ⟨w, some leave⟩

variable {packed : Nat → E} {s : Cut E}

structure Inv (e : Execution E Nat) (packed : Nat → E) (s : Cut E) : Prop where
  bounded : ∀ j, s.window.covers j → j < s.window.ready + 4
  before : ∀ j, s.window.covers j → ∃ u, s.unlock = some u ∧ e.cause (packed j) u

theorem entered {enter : E} (h : Consistent p e) (inv : Inv e packed s)
    (take : Takes p e s enter) {j : Nat} (seen : s.window.covers j) :
    e.cause (packed j) enter := by
  obtain ⟨u,prev,done⟩ := inv.before j seen
  exact h.causeTrans done ((take u prev).link h)

theorem recorded {enter : E} {q j : Nat} {w : DeepEPSenderWindow.Window} (h : Consistent p e)
    (inv : Inv e packed s) (take : Takes p e s enter)
    (done : p.programOrder (packed q) enter) (edge : report 32 s.window q = some w)
    (seen : w.covers j) : e.cause (packed j) enter := by
  rcases (report_covers_exactly edge j).mp seen with earlier | rfl
  · exact entered h inv take earlier
  · exact h.programOrderCausal done

theorem finiteWord {q : Nat} {w : DeepEPSenderWindow.Window} (inv : Inv e packed s)
    (bound : q < s.window.ready + 4) (edge : report 32 s.window q = some w) :
    s.window.ready ≤ w.ready ∧ w.ready ≤ s.window.ready + 4 ∧
    w.ready - s.window.ready < 32 := by
  have limit : w.ready ≤ s.window.ready + 4 := by
    have ok := ready_prefix_packed inv.bounded bound edge
    apply Nat.le_of_not_gt; intro over
    exact Nat.lt_irrefl _ (ok _ over)
  have grows : s.window.ready ≤ w.ready := by
    unfold report at edge
    split at edge
    · cases edge
      generalize (32 : Nat) = fuel
      suffices ∀ v : DeepEPSenderWindow.Window, v.ready ≤ (drain fuel v).ready from
        this (s.window.insert q)
      induction fuel with
      | zero => intro; exact Nat.le_refl _
      | succ n ih =>
        intro v
        rw [drain]
        split
        · exact Nat.le_trans (Nat.le_succ _) (ih v.shift)
        · exact Nat.le_refl _
    · contradiction
  omega

theorem history (h : Consistent p e)
    (steps : CommVerify.Reachable (Step p e packed) {} s) : Inv e packed s := by
  induction steps with
  | initial => constructor <;> simp [DeepEPSenderWindow.Window.covers]
  | step _ action inv =>
    cases action with
    | retry lock leave =>
      exact ⟨inv.bounded,fun _ seen =>
        ⟨_,rfl,h.causeTrans (entered h inv lock seen) (h.programOrderCausal leave)⟩⟩
    | record lock leave done bound edge =>
      refine ⟨?_,fun _ seen => ⟨_,rfl,h.causeTrans
        (recorded h inv lock done edge seen) (h.programOrderCausal leave)⟩⟩
      intro j seen
      have grows := (finiteWord inv bound edge).1
      simp only
      rcases (report_covers_exactly edge j).mp seen with earlier | rfl
      · have lim := inv.bounded _ earlier
        omega
      · omega

end SenderRelay

open SenderRelay
variable {E A : Type}

/-- A single remote put of the peer harness. The prefix ends at the
actual source of the lane-zero processed-tail load (not necessarily
the newest publication). "ready" is after the packing warp's rendezvous,
indexed by absolute ticket in the same source/channel/destination.
Only the caller's mapping to the observed store, not its order wrt
ready, is required.

The caller supplies the serial lock projection and the mapping from
live C++ words to the existing bitmap report. No overflow or aliasing,
no traps, no overlapping epochs. The transport loop is the synchronous
32-stride peer copy, not a claim about an IBGDA NIC or its completion. -/
structure Staged (p : Program E A Nat) (e : Execution E Nat) (ready overwrite : E)
    (j : Nat) where
  packed : Nat → E
  selected : packed j = ready
  cut : Cut E
  prior : CommVerify.Reachable (Step p e packed) {} cut
  q : Nat
  enter : E
  take : Takes p e cut enter
  done : p.programOrder (packed q) enter
  -- A tail release at L605 can occur only when offset == 0.
  offset : q = cut.window.ready
  next : DeepEPSenderWindow.Window
  advance : DeepEPSenderWindow.report 32 cut.window q = some next
  tail : E
  held : p.programOrder enter tail
  tailValue : p.writeValue tail = next.ready
  sample : E
  handoff : Pair p e tail sample
  -- L657: leader's selected read followed by the new warp barrier.
  arrive : E
  depart : Fin 32 → E
  afterLoad : p.programOrder sample arrive
  sync : ∀ lane, arrive = depart lane ∨ e.cause arrive (depart lane)
  first : Nat
  count : Nat
  issue : count = min (e.readValue sample - first) 2
  inside : first ≤ j ∧ j < first + count
  fits : first % 4 + count ≤ 4
  width : Nat
  byte : Fin width
  -- Per-lane iteration i stores byte lane + 32*i of this put.
  dst : Nat → A
  store : Fin 32 → Nat → E
  body : ∀ (l : Fin 32) (i : Nat), l.val + 32*i < count * width →
    p.programOrder (depart l) (store l i) ∧ p.access (store l i) = .write ∧
    p.address (store l i) = dst (first % 4 * width + (l.val + 32*i))
  identify : let k := (j-first)*width + byte.val
    overwrite = store ⟨k % 32, Nat.mod_lt _ (by decide)⟩ (k / 32)

namespace Staged
variable {p : Program E A Nat} {e : Execution E Nat} {ready overwrite : E} {j : Nat}
  (s : Staged p e ready overwrite j)

include s

theorem picked (h : Consistent p e) : j < s.next.ready := by
  have val := (h.valueAgreement s.handoff.read).trans
    ((congrArg p.writeValue s.handoff.rf).trans s.tailValue)
  have count := s.issue
  have inside := s.inside
  omega

-- The source of the sampled release can be a different transaction
-- from j, filling a lower hole after j was already packed.
theorem toLoad (h : Consistent p e) : e.cause ready s.sample := by
  have done := recorded h (history h s.prior) s.take s.done s.advance (.inl (s.picked h))
  rw [s.selected] at done
  exact h.causeTrans done (h.causeTrans (h.programOrderCausal s.held) (s.handoff.link h))

theorem shortShift (h : Consistent p e) :
    s.next.ready - s.cut.window.ready < 32 :=
  (finiteWord (history h s.prior) (by have t := s.offset; omega : s.q < s.cut.window.ready + 4)
    s.advance).2.2

theorem byteSite : ∃ l, p.programOrder (s.depart l) overwrite ∧
    p.access overwrite = .write ∧
    p.address overwrite = s.dst (j % 4 * s.width + s.byte.val) := by
  let k := (j-s.first) * s.width + s.byte.val
  let l : Fin 32 := ⟨k % 32,Nat.mod_lt _ (by decide)⟩
  have pos : j - s.first + 1 ≤ s.count := by have t := s.inside; omega
  have lim := Nat.mul_le_mul_right s.width pos
  rw [Nat.succ_mul] at lim
  have inRange : k < s.count * s.width := by
    unfold k; have t := s.byte.isLt; omega
  have split : l.val + 32*(k/32) = k := Nat.mod_add_div k 32
  obtain ⟨po,wr,addr⟩ := s.body l (k / 32) (split.symm ▸ inRange)
  rw [split] at addr
  have index : s.first % 4 + (j - s.first) = j % 4 := by
    have room := s.fits
    have start := s.inside
    omega
  simp only [s.identify]
  refine ⟨l,po,wr,addr.trans (congrArg s.dst ?_)⟩
  unfold k
  rw [← Nat.add_assoc,← Nat.add_mul,index]

theorem ordered (h : Consistent p e) : e.cause ready overwrite := by
  obtain ⟨l,po,_⟩ := s.byteSite
  have left := h.causeTrans (s.toLoad h) (h.programOrderCausal s.afterLoad)
  have right := h.programOrderCausal po
  rcases s.sync l with same | edge
  · rw [same] at left
    exact h.causeTrans left right
  · exact h.causeTrans left (h.causeTrans edge right)

#assert_proof_axioms SenderRelay.history
#assert_proof_axioms picked
#assert_proof_axioms toLoad
#assert_proof_axioms shortShift
#assert_proof_axioms byteSite
#assert_proof_axioms ordered

end Staged
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin
