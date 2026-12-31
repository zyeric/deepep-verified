import RdmaWindow

namespace N9.Handoff.Cache.Fixed.Rdma
open CommVerify CommVerify.Transport JointReceiver

/-- Normal-mode peer indices. Gaps in the increasing SQ sequence are
legal. The head AMO returning in the other direction uses channel+2. -/
def rc (peer width id : Nat) := peer * width + id % width
def forward (s d c : Fin 2) (width epoch : Nat) : Transport.Queue :=
  ⟨s,d,rc d width c,epoch⟩
def reverseHead (s d c : Fin 2) (width epoch : Nat) : Transport.Queue :=
  ⟨d,s,rc s width (c.val+2),epoch⟩

theorem alias (s d c : Fin 2) (epoch : Nat) :
    forward d s c 2 epoch = reverseHead s d c 2 epoch := by
  simp [forward,reverseHead,rc]

/-- The 32-bit counter is decoded only for nonnegative signed results.
The external mixed-width read must supply an authentic low word. -/
def low (raw : Nat) := raw % 4294967296

structure Signal (m : Notice) (ticket acquire raw : Nat) : Prop where
  intact : low raw = m.limit % 4294967296
  bounded : m.limit < 2147483648
  tested : ticket < low raw
  visible : m.flag ≤ acquire

theorem Signal.inside {m : Notice} {ticket acquire raw : Nat}
    (a : Signal m ticket acquire raw) : ticket < m.limit := by
  have seen := a.tested
  rw [a.intact,Nat.mod_eq_of_lt (Nat.lt_trans a.bounded (by decide))] at seen
  exact seen

/-- Per two-ticket chunk the put reserves consecutive entries. The
add may have a gap. Its cumulative low word is the clipped chunk end. -/
structure Chunk where
  first : Nat
  count : Nat
  amo : Nat
  bounded : 0 < count ∧ count ≤ 32
  gap : first + count ≤ amo

def Chunk.put (batch : Chunk) (key : Transport.Queue) (off : Fin batch.count) : Segment :=
  ⟨⟨key,batch.first⟩,batch.count,off⟩

/-- A common sender and destination graph per remote link for this
forwarder. Metadata inspections and selected TMA loads allow distinct
read events, but share writes, coherence, arrival times and RF map. -/
structure Link (s d c : Fin 2) (ts : List Ticket) (cached : Bool)
    (input : Nat → Packet) where
  remote : s ≠ d
  width : Nat
  positive : 0 < width
  epoch : Nat
  fabric : Fabric
  chunk : Nat → Chunk
  ordered : ∀ i j, i < j → j * 2 < ts.length → (chunk i).amo < (chunk j).first
  offset : ∀ q : Fin ts.length, Fin (extent cached) → Fin (chunk (q.val/2)).count
  notice : Fin ts.length → Notice
  raw : Fin ts.length → Nat
  signal : ∀ q, Signal (notice q) q ts[q].acquire (raw q)
  sameIssue : ∀ q j, ts[q].post = ts[j].post → notice q = notice j
  target : ∀ q, (notice q).marker.queue = forward s d c width epoch
  authentic : ∀ j, ∃ i, i * 2 < ts.length ∧ (notice j).limit = min (2*i+2) ts.length ∧
    (notice j).marker.seq = (chunk i).amo
  applied : ∀ q, (notice q).applied fabric
  exported : ∀ q, (notice q).fenced fabric
  S : Type
  SA : Type
  src : Ring ts cached S SA
  localLayout : Layout (ts := ts) (cached := cached) src
  emitted : ∀ q b, src.p.writeValue (src.write q b) = input q.val b.val
  dma : ∀ q b, Transport.Access src q b
  ready : ∀ q b, ts[q].admit ≤ src.arrival (src.write q b) ∧
    src.arrival (src.write q b) ≤ (src.view q b).observed ∧
    (src.view q b).observed ≤ ts[q].post
  E : Type
  A : Type
  dst : Ring ts cached E A
  remoteLayout : Layout (ts := ts) (cached := cached) dst
  taken : ∀ q b, (src.view q b).served ≤ dst.arrival (dst.write q b)
  transported : ∀ q b, dst.p.writeValue (dst.write q b) = src.x.readValue (src.read q b)
  home : ∀ q b, Covered fabric
    ((chunk (q.val/2)).put (forward s d c width epoch) (offset q b)).work
    (dst.arrival (dst.write q b))

variable {s d c : Fin 2} {ts : List Ticket} {cached : Bool} {input : Nat → Packet}
namespace Link
variable (u : Link s d c ts cached input)

def segment (q : Fin ts.length) (b : Fin (extent cached)) :=
  (u.chunk (q.val/2)).put (forward s d c u.width u.epoch) (u.offset q b)

/-- Derive cumulative coverage even when the observed signal is for a
later chunk. A cached tail can serve several inspections. -/
theorem priorPut (q : Fin ts.length) (b : Fin (extent cached)) (j : Fin ts.length)
    (live : q.val < (u.notice j).limit) : (u.segment q b).before (u.notice j).marker := by
  obtain ⟨i,hi,lim,marker⟩ := u.authentic j
  refine ⟨(u.offset q b).isLt,(u.target j).symm,?_⟩
  change (u.chunk (q.val/2)).first + (u.chunk (q.val/2)).count ≤ _
  rw [marker]
  apply Nat.le_trans (u.chunk (q.val/2)).gap
  rcases Nat.lt_or_eq_of_le (show q.val/2 ≤ i by omega) with earlier | same
  · have := u.ordered _ _ earlier hi
    have := (u.chunk i).gap
    omega
  · exact Nat.le_of_eq (congrArg (fun k => (u.chunk k).amo) same)

theorem arrives (q : Fin ts.length) (b : Fin (extent cached)) :
    u.dst.arrival (u.dst.write q b) ≤ ts[q].acquire :=
  Nat.le_trans (delivery (u.priorPut q b q (u.signal q).inside) (u.applied q)
    (u.exported q) (u.home q b)) (u.signal q).visible

theorem dmaEnds (q : Fin ts.length) (b : Fin (extent cached)) :
    (u.src.view q b).served ≤ ts[q].acquire :=
  Nat.le_trans (u.taken q b) (u.arrives q b)

theorem safeOverwrite (h : Check ts) (q j : Fin ts.length) (b : Fin (extent cached))
    (lt : q.val < j.val) (same : q.val % 4 = j.val % 4) :
    (u.src.view q b).served < ts[j].admit ∧ ts[q].finish < ts[j].admit := by
  have after := prior h q j lt same
  exact ⟨Nat.lt_of_le_of_lt (u.dmaEnds q b) (Nat.lt_trans (h.1 q).2.2.2.1 after),after⟩

def sender (h : Check ts) : Window (ts := ts) (cached := cached) u.src :=
  ⟨u.localLayout,h,fun q b => ⟨(u.ready q b).1,
    Nat.le_trans (u.ready q b).2.1 (Nat.le_trans (u.ready q b).2.2
      (Nat.le_of_lt (Nat.lt_trans (h.1 q).2.2.1 (h.1 q).2.2.2.1)))⟩⟩

theorem capture (h : Check ts) (q : Fin ts.length) (b : Fin (extent cached)) :
    Exact u.src q b :=
  (u.sender h).identify q b (u.dma q b) (u.ready q b).2.1
    (Nat.le_trans (u.dmaEnds q b) (Nat.le_of_lt (h.1 q).2.2.2.1))

theorem contents (h : Check ts) (q : Fin ts.length) (b : Fin (extent cached)) :
    u.dst.p.writeValue (u.dst.write q b) = input q.val b.val :=
  (u.transported q b).trans ((u.capture h q b).2.trans (u.emitted q b))

end Link

/-- Supply a read path only for bytes actually used by the forwarder. -/
structure Reader (u : Link s d c ts cached input) (need : Nat → Nat → Prop) (out : Nat → Packet) where
  read : Fin ts.length → Fin (extent cached) → u.E
  view : Fin ts.length → Fin (extent cached) → ProxySnapshot.Lookup
  access : ∀ (q : Fin ts.length) (b : Fin (extent cached)), need q b →
    Transport.Access {u.dst with read,view} q b
  window : ∀ (q : Fin ts.length) (b : Fin (extent cached)), need q b →
    (view q b).observed = ts[q].acquire ∧ (view q b).served ≤ ts[q].finish
  seen : ∀ (q : Fin ts.length) (b : Fin (extent cached)), need q b →
    out q b = u.dst.x.readValue (read q b)

namespace Reader
variable {u : Link s d c ts cached input} {need : Nat → Nat → Prop} {out : Nat → Packet}
    (v : Reader u need out)

def graph : Ring ts cached u.E u.A := {u.dst with read := v.read, view := v.view}

def receiver (h : Check ts) : Window (ts := ts) (cached := cached) v.graph where
  offset := u.remoteLayout.offset
  injective := u.remoteLayout.injective
  region := u.remoteLayout.region
  layout := u.remoteLayout.layout
  check := h
  inside := by
    intro q b
    obtain ⟨begin_,prior_,_⟩ := u.ready q b
    have safe := (u.dma q b).valid
    exact ⟨Nat.le_trans begin_ (Nat.le_trans prior_
      (Nat.le_trans safe.1 (Nat.le_trans safe.2.1 (u.taken q b)))),
      Nat.le_trans (u.arrives q b) (Nat.le_of_lt (h.1 q).2.2.2.1)⟩

theorem physical (h : Check ts) (q : Fin ts.length) (b : Fin (extent cached))
    (live : need q b) :
    Exact u.src q b ∧ Exact v.graph q b ∧ out q b = input q b := by
  obtain ⟨observed,finish⟩ := v.window q b live
  have atRead : v.graph.arrival (v.graph.write q b) ≤ (v.graph.view q b).observed := by
    change u.dst.arrival (u.dst.write q b) ≤ (v.view q b).observed
    rw [observed]
    exact u.arrives q b
  have rf := (v.receiver h).identify q b (v.access q b live) atRead finish
  exact ⟨u.capture h q b,rf,(v.seen q b live).trans (rf.2.trans (u.contents h q b))⟩

noncomputable def attach (h : Check ts) : Raw ts (extent cached) input out need where
  E := u.E
  A := u.A
  memory := adapt (v.receiver h) (fun q b a =>
    ⟨v.access q b a,(v.window q b a).1,(v.window q b a).2,(v.physical h q b a).2.1⟩)
  emitted := u.contents h
  seen := v.seen

end Reader
#assert_proof_axioms Link.arrives
#assert_proof_axioms Link.safeOverwrite
#assert_proof_axioms Link.capture
#assert_proof_axioms Reader.physical
#assert_proof_axioms Reader.attach
end N9.Handoff.Cache.Fixed.Rdma
