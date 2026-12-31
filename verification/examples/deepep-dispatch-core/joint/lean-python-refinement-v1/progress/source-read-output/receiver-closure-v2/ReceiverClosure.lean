import ReceiverLanes
import N9ReceiverCreditV2
import ReceiverProxy

/-! A conditional receiver safety theorem for a single queue. Generic
reads use the shared event graph, async reads a separate validation
contract. Reverse credit excludes later actual sources without adding a
release/acquire edge to a relaxed notification. -/
namespace N9.ReceiverClosure
open CommVerify.EventGraph CommVerify.ProxySnapshot
open N9.ReceiverLanes N9.ReceiverCreditV2

abbrev Addr := Nat × Nat
abbrev RecordByte := Fin 576

def packed (q : Nat) (i : RecordByte) := 576 * (q % 4) + i.val
def widen (b : ReceiverLanes.Byte) : RecordByte := ⟨b.val,by omega⟩

theorem collide {i j : Nat} {b k : RecordByte} (eq : packed i b = packed j k) :
    b = k ∧ (i = j ∨ i + 4 ≤ j ∨ j + 4 ≤ i) := by
  unfold packed at eq
  constructor
  · apply Fin.ext
    omega
  · omega

/-- The actual byte range of one potentially vector or async read.
Padding 568..575 is in the writer census but has no consumer. -/
def actor (l : Lane) (b : ReceiverLanes.Byte) : Reader :=
  if b.val < 528 then .inbound
  else if b.val < 536 then .metadata l
  else if b.val < 552 then .index ⟨l.val % 4,by omega⟩
  else .weight ⟨l.val % 4,by omega⟩

theorem participant {l : Lane} {b : ReceiverLanes.Byte} (a : Accessed l b) :
    (actor l b).lane = l := by
  simp only [Accessed, Fin.ext_iff, Fin.val_zero] at a
  apply Fin.ext
  by_cases lo : b.val < 528
  · simp [actor,lo,Reader.lane]
    omega
  by_cases mid : b.val < 536
  · simp [actor,lo,mid,Reader.lane]
  by_cases k : b.val < 552 <;> simp [actor,lo,mid,k,Reader.lane] <;> omega

/-- Hidden/scales have a single async reader. TopK index and weight each
have four readers, each with a distinct four-byte slice. -/
theorem geometry (l : Lane) (b : ReceiverLanes.Byte) :
    Accessed l b ↔
      (l = 0 ∧ b.val < 528) ∨
      (528 ≤ b.val ∧ b.val < 536) ∨
      (l.val < 4 ∧ 536 + 4*l.val ≤ b.val ∧ b.val < 540 + 4*l.val) ∨
      (l.val < 4 ∧ 552 + 4*l.val ≤ b.val ∧ b.val < 556 + 4*l.val) := by
  simp only [Accessed, Fin.ext_iff, Fin.val_zero]
  omega

structure Run where
  t : Timeline
  used : Nat
  buffer : Nat
  event : Nat → Ticket
  put : Nat → RecordByte → Nat
  value : Nat → RecordByte → Nat
  pub : Nat → HopperRelease.Publication
  first : Nat → Nat
  flag : Nat → Nat
  delivered : Nat → Nat
  lookup : Nat → ReceiverLanes.Byte → Lookup

abbrev Graph := Program Nat Addr Nat
abbrev Observation := Execution Nat Nat

/-- A structural census by *allocation*, without any ordering or data RF.
The issued prefix may be longer than the consumed prefix. -/
structure Layout (p : Graph) (d : Run) : Prop where
  length : d.used ≤ d.t.limit
  index : ∀ q, q < d.used → (d.event q).q = q
  writer : ∀ q, q < d.t.limit → ∀ i,
    p.access (d.put q i) = .write ∧ ¬ p.initializes (d.put q i) ∧
    p.address (d.put q i) = (d.buffer,packed q i) ∧
    p.writeValue (d.put q i) = d.value q i ∧ d.value q i < 256
  identity : ∀ q, q < d.used → ∀ b, (d.event q).write b = d.put q (widen b)
  reader : ∀ q, q < d.used → ∀ l b, Accessed l b →
    p.address ((d.event q).read l b) = (d.buffer, packed q (widen b))
  owners : ∀ z, p.access z = .write → (p.address z).1 = d.buffer →
    (p.address z).2 < 2304 → p.initializes z ∨ ∃ j, j < d.t.limit ∧ ∃ k, z = d.put j k

/-- Publication of the first covering tail, plus the issuer's prefix
property for all later qualifying writes (even duplicate counts). The
physical-to-generic bridge is an explicit assumption. -/
structure Release (p : Graph) (x : Observation) (d : Run) (q : Nat) : Prop where
  basic : (d.pub q).basic
  law : (d.pub q).fenceLaw
  registered : (d.pub q).participates
  arrival : ∀ b, d.delivered ((d.event q).write b) = ((d.pub q).bytes b).delivered
  firstFlag : d.flag (d.first q) = (d.pub q).flagVisible
  bridge : ∀ b, d.delivered ((d.event q).write b) ≤ d.flag (d.first q) →
    x.cause ((d.event q).write b) (d.first q)
  signals : ∀ s, p.access s = .write → p.address s = p.address ((d.event q).poll 0) →
    q < p.writeValue s → p.release s ∧ (s = d.first q ∨ p.programOrder (d.first q) s)

variable {p : Graph} {x : Observation} {d : Run} {q : Nat}

theorem Release.arrived (e : Release p x d q) (b : ReceiverLanes.Byte) :
    d.delivered ((d.event q).write b) ≤ (d.pub q).flagVisible := by
  rw [e.arrival]
  exact HopperRelease.atFlag e.law e.registered b

theorem Release.publish (ok : Consistent p x) (num : (d.event q).q = q)
    (e : Release p x d q) : Published p x (d.event q) := by
  intro s w addr gt
  rw [num] at gt
  obtain ⟨rel,later⟩ := e.signals s w addr gt
  refine ⟨rel, ?_⟩
  intro b
  have before := e.bridge b (by rw [e.firstFlag]; exact e.arrived b)
  rcases later with rfl | after
  · exact before
  · exact ok.causeTrans before (ok.programOrderCausal after)

/-- The asynchronous read may have an earlier effective observation
time than its actual retirement. Capture is per byte, not per record. -/
structure Pull (x : Observation) (d : Run) (q : Nat) : Prop where
  request : ∀ b : ReceiverLanes.Byte, b.val < 528 → (d.lookup q b).observed = (d.pub q).acquired
  well : ∀ b : ReceiverLanes.Byte, b.val < 528 → (d.lookup q b).wellFormed
  finish : ∀ b : ReceiverLanes.Byte, b.val < 528 → (d.lookup q b).served ≤ d.t.done q .inbound
  serial : ∀ b : ReceiverLanes.Byte, b.val < 528 →
    SerialAt x d.delivered ((d.event q).read 0 b) (d.lookup q b)

/-- Uniformly sufficient for arbitrary delivery at or before the flag.
For the original, the absence of an import instruction leaves the
effective snapshot point as a separate hardware obligation. -/
def Adequate (d : Run) (q : Nat) : Prop :=
  ∀ b : ReceiverLanes.Byte, b.val < 528 → (d.pub q).flagVisible ≤ (d.lookup q b).validated

theorem freshPull (pub : Release p x d q) (pull : Pull x d q)
    (h : ∀ b : ReceiverLanes.Byte, b.val < 528 →
      (d.lookup q b).reuse = false ∨ (d.lookup q b).imported) : Adequate d q := by
  intro b lo
  have fresh := Lookup.sufficient (pull.well b lo) (h b lo)
  rw [pull.request b lo] at fresh
  exact Nat.le_trans pub.basic.2.2.2.1 fresh

/-- A common operational embedding, not the assertion that PTX gives a
synchronizes-with edge for a relaxed head and volatile poll. -/
structure Realized (p : Graph) (x : Observation) (d : Run) : Prop where
  graph : Consistent p x
  layout : Layout p d
  credit : Realization d.t
  ctl : ∀ q, q < d.used → Control p x (d.event q)
  pub : ∀ q, q < d.used → Release p x d q
  pull : ∀ q, q < d.used → Pull x d q
  -- Any actual data response requires a previously issued source.
  response : ∀ q, q < d.used → ∀ l b, Accessed l b → ∀ j, j < d.t.limit → ∀ i,
    x.readsFrom ((d.event q).read l b) = d.put j i → d.t.issue j ≤ d.t.done q (actor l b)
  -- A version delivered before the next request cannot be serialized
  -- after it at the same physical byte.
  serialize : ∀ a j, a < d.t.limit → j < d.t.limit → ∀ i,
    p.address (d.put a i) = p.address (d.put j i) →
    d.delivered (d.put a i) < d.t.issue j → x.coherence (d.put a i) (d.put j i)

/-- Even an old byte *outside* the inbound copy was delivered before
the old inbound operation finished. Only that operation's completion
is needed as a lower bound on the later writer's issue time. -/
theorem committed (h : Realized p x d) (used : q < d.used) (b : ReceiverLanes.Byte) :
    d.delivered (d.put q (widen b)) ≤ d.t.done q .inbound := by
  rw [← h.layout.identity q used b]
  have e := h.pub q used
  have u := h.pull q used
  have v := u.well 0 (by decide)
  have after := Nat.le_trans v.1 (Nat.le_trans v.2.1 (u.finish 0 (by decide)))
  rw [u.request 0 (by decide)] at after
  exact Nat.le_trans (e.arrived b) (Nat.le_trans e.basic.2.2.2.1 after)

theorem candidates (h : Realized p x d) (used : q < d.used)
    (l : Lane) (b : ReceiverLanes.Byte) (access : Accessed l b) :
    ∀ z, p.access z = .write → p.address z = p.address ((d.event q).read l b) →
    z = (d.event q).write b ∨ x.coherence z ((d.event q).write b) ∨
      x.readsFrom ((d.event q).read l b) ≠ z := by
  intro z wr loc
  rw [h.layout.reader q used l b access] at loc
  have live := Nat.lt_of_lt_of_le used h.layout.length
  obtain ⟨w,nonInit,addr,_⟩ := h.layout.writer q live (widen b)
  rw [h.layout.identity q used b]
  have small : (p.address z).2 < 2304 := by
    rw [loc]
    simp only [packed,widen]
    omega
  rcases h.layout.owners z wr (by rw [loc]) small with init | ⟨j,issued,k,eq⟩
  · exact .inr (.inl (h.graph.initializationCoherent wr w (loc.trans addr.symm) init nonInit))
  subst z
  have other := (h.layout.writer j issued k).2.2.1
  have alias := (other.symm.trans loc)
  obtain ⟨same,split⟩ := collide (congrArg Prod.snd alias)
  subst k
  rcases split with eq | older | later
  · subst j
    exact .inl rfl
  · have beforeNext := retired h.credit live older .inbound
    have time := Nat.lt_of_le_of_lt (committed (q:=j) h (by omega) b) beforeNext
    exact .inr (.inl (h.serialize j q issued live _ (loc.trans addr.symm) time))
  · exact .inr (.inr fun rf => no_future h.credit issued later (actor l b)
      (h.response q used l b access j issued _ rf))

def Correct (x : Observation) (d : Run) (q : Nat) : Prop :=
  ∀ l b, Accessed l b →
    x.readsFrom ((d.event q).read l b) = d.put q (widen b) ∧
    x.readValue ((d.event q).read l b) = d.value q (widen b) ∧
    x.readValue ((d.event q).read l b) < 256

/-- No RF source or data value for the payload, scales, metadata, indices
or weights is supplied. Any later write, including one in an in-flight
prefix, must wait for the old ticket's relevant physical readers. -/
theorem close (h : Realized p x d) (used : q < d.used)
    (lanes : Routed x (d.event q)) (asyncView : Adequate d q) : Correct x d q := by
  intro l b access
  have ctl := h.ctl q used
  have rd := ctl.data l b access
  have rel := h.pub q used
  have notOld : ¬ x.coherence (x.readsFrom ((d.event q).read l b)) ((d.event q).write b) := by
    by_cases lo : b.val < 528
    · have leader : l = 0 := by
        rcases access with a | a | a
        · exact a.2
        · omega
        · omega
      subst l
      exact excludeOlder ((h.pull q used).serial b lo)
        (Nat.le_trans (rel.arrived b) (asyncView b lo))
    · have pub := rel.publish h.graph (h.layout.index q used)
      exact h.graph.noOlderSource rd
        (orderedGenericRouted h.graph ctl pub lanes l b access (by omega))
  obtain ⟨rf,val⟩ := current h.graph rd notOld (candidates h used l b access)
  rw [h.layout.identity q used b] at rf val
  obtain ⟨_,_,_,v,small⟩ := h.layout.writer q (Nat.lt_of_lt_of_le used h.layout.length) (widen b)
  exact ⟨rf,val.trans v,by rw [val,v]; exact small⟩

theorem original_under_conditions (h : Realized p x d)
    (coverage : ∀ j, j < d.used → AllCovered x (d.event j))
    (fresh : ∀ j, j < d.used → ∀ b : ReceiverLanes.Byte, b.val < 528 →
      (d.lookup j b).reuse = false) :
    ∀ j, j < d.used → Correct x d j := by
  intro j used
  apply close h used (route h.graph (h.ctl j used) (coverage j used))
  exact freshPull (h.pub j used) (h.pull j used) fun b lo => .inl (fresh j used b lo)

/-- A single coalesced response is a stronger, optional implementation
hypothesis. This does not follow merely from seeing one static LDG. -/
theorem byBroadcast (h : Realized p x d) (used : q < d.used)
    (i : Issue) (law : BroadcastLaw p x (d.event q) i)
    (together : (d.event q).batchFirst = (d.event q).q → ∀ l, Together i l)
    (view : Adequate d q) : Correct x d q :=
  close h used (route h.graph (h.ctl q used) (byIssue (h.ctl q used) i law together)) view

/-- Each byte of a consumed record has at least one actual reader. -/
theorem everyByte (b : ReceiverLanes.Byte) : ∃ l, Accessed l b := by
  by_cases k : b.val < 536
  · exact ⟨0, by simp [Accessed]; omega⟩
  · exact ⟨⟨(b.val - 536) % 16 / 4,by omega⟩,.inr (.inr ⟨by omega,rfl⟩)⟩

/-- In particular any two readers of the same byte agree on its
generation, including the high half of every metadata load. -/
theorem same_generation (h : Correct x d q) (a b : Lane) (off : ReceiverLanes.Byte)
    (ra : Accessed a off) (rb : Accessed b off) :
    x.readsFrom ((d.event q).read a off) = x.readsFrom ((d.event q).read b off) ∧
    x.readValue ((d.event q).read a off) = x.readValue ((d.event q).read b off) :=
  ⟨(h a off ra).1.trans (h b off rb).1.symm,
   (h a off ra).2.1.trans (h b off rb).2.1.symm⟩

#assert_proof_axioms collide
#assert_proof_axioms participant
#assert_proof_axioms geometry
#assert_proof_axioms Release.publish
#assert_proof_axioms freshPull
#assert_proof_axioms committed
#assert_proof_axioms candidates
#assert_proof_axioms close
#assert_proof_axioms original_under_conditions
#assert_proof_axioms byBroadcast
#assert_proof_axioms everyByte
#assert_proof_axioms same_generation
end N9.ReceiverClosure
