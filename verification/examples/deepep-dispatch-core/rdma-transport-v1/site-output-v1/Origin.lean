import OriginCandidates

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Origin
open CommVerify.EventGraph Prehead

def group (s : Fin 2) := columnsOf (Sampled.heads s)
def reports (s : Fin 2) := if s = 0 then Sampled.ss0 else Sampled.ss1
def ranges (s : Fin 2) := if s = 0 then Sampled.bs0 else Sampled.bs1

theorem size (s : Fin 2) : (group s).count = 64 := (Sampled.samples s).1

theorem observed (s : Fin 2) : Fits (Sampled.heads s) (reports s) (ranges s) := by
  have casesOn : s = 0 ∨ s = 1 := by omega
  rcases casesOn with rfl|rfl
  · exact Sampled.fit0
  · exact Sampled.fit1

variable {E A : Type}
abbrev Refund (s : Fin 2) (p : Program E A Nat) (e : Execution E Nat) :=
  Return (group s) (entries (reports s)) p e

-- A single control run is shared by all projected weights. Inject only
-- the physical premises. The measured head, grant and route tables
-- supply the finite control facts in run below.
structure Channel (s : Fin 2) (p : Program E A Nat) (e : Execution E Nat) where
  forward : Forward (group s) p e
  matched : forward.offers = peerRanges (ranges s)
  back : Refund s p e
  shared : Shared p e forward back (operands (reports s))
  ok : Consistent p e
  tail : Tail (group s).count p
  pass : ∀ r q, q < (group s).count → tail.passes e r q
  transfer : ∀ r q, q < (group s).count →
    Crossing p e (tail.poll r q) (inspectAt forward r q)
  stamp : E → Nat
  mono : ∀ {a b}, e.cause a b → stamp a < stamp b

variable {p : Program E A Nat} {e : Execution E Nat} {s : Fin 2}

def Channel.run (c : Channel s p e) :
    Run c.forward c.back (operands (reports s)) where
  shared := c.shared
  ok := c.ok
  small := (observed s).1
  valid := by rw [c.matched]; exact (observed s).2.2.1
  folded := (observed s).2.1
  room := (observed s).2.2.2.1
  size := by simp [group,columnsOf]
  tail := c.tail
  pass := c.pass
  transfer := c.transfer
  stamp := c.stamp
  mono := c.mono

-- Every physical byte projects the same counter, credit updates and
-- credit observations. The replacement depends on that particular byte.
structure Binding (c : Channel s p e) (put : Nat → E) where
  back : Refund s p e
  issue : back.issue = c.back.issue
  poll : back.poll = c.back.poll
  credit : back.credit = c.back.credit
  writes : ∀ q, q < 64 → back.replace q = put q
  typed : ∀ q, q < 64 → p.access (back.replace q) = .write ∧ ¬p.initializes (back.replace q)

def atDest (l : Layout p) (s : Fin 2) (k i : Fin 4) (q : Nat) :=
  l.write (deliveredBy s q (weight k i))

def atSender (l : Layout p) (s : Fin 2) (k i : Fin 4) (q : Nat) :=
  l.write (packed s q (weight k i))

-- Per-field linkage between the entry cut (a scalar word), destination
-- events (projected bytes), physical copies and the asynchronous services.
structure Context (p : Program E A Nat) (e : Execution E Nat) where
  layout : Layout p
  channel : ∀ s, Channel s p e
  wire : ∀ s k i, Binding (channel s) (atDest layout s k i)
  buf : ∀ k i, Binding (channel 0) (atSender layout 0 k i)
  dstAddr : ∀ s q, q < 64 → ∀ k i,
    p.address (atDest layout s k i q) = layout.addr (8,arrival s q (weight k i))
  srcAddr : ∀ q, q < 64 → ∀ k i,
    p.address (atSender layout 0 k i q) = layout.addr (0,staging q (weight k i))
  remote : ∀ q, q < 64 → ∀ k i,
    Crossing p e ((wire 0 k i).back.replace q) ((channel 0).tail.signal (q/2))
  localPath : ∀ q, q < 64 → ∀ k i,
    ∃ a, Nonempty (LocalReady p e q ((wire 1 k i).back.replace q) a) ∧
      Crossing p e a ((channel 1).tail.signal (q/2))
  relay : ∀ q, q < 64 → ∀ k i, Pack.Relay p e q
    ((buf k i).back.replace q) ((wire 0 k i).back.replace q)
  initial : Fin 2 → Nat → Fin 4 → E
  load : Fin 2 → Nat → Fin 4 → E
  weightBase : Fin 2 → Nat → A
  separate : ∀ s t a b, a < 2048 → b < 2048 → weightBase s a = weightBase t b → s = t ∧ a = b
  inputs : ∀ w, p.access w = .write →
    (∀ s a, a < 2048 → p.address w ≠ weightBase s a) ∨
    ∃ s q k, q < 128 ∧ w = initial s q k ∧ p.address w = weightBase s (inputOffset q k)
  input : ∀ s q, q < 64 → ∀ k,
    let r := load s q k
    let w := initial s q k
    p.access r = .read ∧ p.access w = .write ∧ p.address r = p.address w ∧
    e.cause w r ∧ p.writeValue w = (Sampled.src s q k).2 ∧
    p.address w = weightBase s (inputOffset q k)
  -- The word load and the projected bytes of its pack store are
  -- executed by the same packing lane. Value equality alone is weaker.
  packOrder : ∀ s q, q < 64 → ∀ k i,
    p.programOrder (load s q k) (atSender layout s k i q)
  store : ∀ s q, q < 64 → ∀ k i,
    p.writeValue (atSender layout s k i q) = Pack.octet (e.readValue (load s q k)) i.val
  fetch : Fin 2 → Nat → Nat → E
  actual : ∀ s q, q < 64 → ∀ k i,
    let u := fetch s q (weight k i)
    (channel s).forward.payload 7 q u ∧ p.access u = .read ∧
    p.address u = layout.addr (8,arrival s q (weight k i))
  view : ∀ s q, q < 64 → ∀ k i,
    Import (channel s).run 7 q (fetch s q (weight k i))

namespace Context
variable (m : Context p e)

def rdma (s : Fin 2) (q b : Nat) := m.layout.write (deliveredBy s q b)

theorem land (s : Fin 2) (k i : Fin 4) (q : Nat) (hq : q < 64) :
    Landing p e q ((m.wire s k i).back.replace q) ((m.channel s).tail.signal (q/2)) := by
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl|rfl
  · exact .put (m.remote q hq k i)
  · obtain ⟨a,⟨ready⟩,cross⟩ := m.localPath q hq k i
    exact .bypass a ready cross

theorem cell (s : Fin 2) (k i : Fin 4) :
    Cell (m.channel s).run (m.wire s k i).back where
  issue := (m.wire s k i).issue
  poll := (m.wire s k i).poll
  credit := (m.wire s k i).credit
  typed q h := (m.wire s k i).typed q (by rwa [size] at h)
  land q h := m.land s k i q (by rwa [size] at h)
  writersAt := by
    intro q h u wr eq
    rw [size] at h
    rw [(m.wire s k i).writes q h,m.dstAddr s q h] at eq
    rcases destinationWriters m.layout s (weightAt k i) wr eq with init|⟨t,ht,same,put⟩
    · exact .inl init
    · refine .inr ⟨t,by rwa [size],same,?_⟩
      rw [(m.wire s k i).writes t ht]
      exact put

def stage (k i : Fin 4) :
    Pack.Stage (m.channel 0).run (m.wire 0 k i).back where
  buf := (m.buf k i).back
  issue := (m.buf k i).issue
  poll := (m.buf k i).poll
  credit := (m.buf k i).credit
  typed q h := (m.buf k i).typed q (by rwa [size] at h)
  owners := by
    intro q h u wr eq
    rw [size] at h
    rw [(m.buf k i).writes q h,m.srcAddr q h] at eq
    rcases stagingWriters m.layout (weightAt k i) wr eq with init|⟨t,ht,same,put⟩
    · exact .inl init
    · refine .inr ⟨t,by rwa [size],same,?_⟩
      rw [(m.buf k i).writes t ht]
      exact put
  leg q h := m.relay q (by rwa [size] at h) k i

theorem inputSource (s : Fin 2) (q : Nat) (h : q < 64) (k : Fin 4) :
    e.readsFrom (m.load s q k) = m.initial s q k ∧
    e.readValue (m.load s q k) = (Sampled.src s q k).2 := by
  obtain ⟨rd,_,eq,before,value,origin⟩ := m.input s q h k
  have ok := (m.channel s).ok
  have bound : inputOffset q k < 2048 := by unfold inputOffset; omega
  have rf : e.readsFrom (m.load s q k) = m.initial s q k := by
    apply ok.readsFromUnique rd before
    intro u wr same
    have atInput := (same.trans eq).trans origin
    rcases m.inputs _ wr with disjoint | ⟨t,v,l,hv,rfl,addr⟩
    · exact False.elim (disjoint s _ bound atInput)
    obtain ⟨rfl,off⟩ := m.separate t s _ _ (by unfold inputOffset; omega) bound (addr.symm.trans atInput)
    unfold inputOffset at off
    have row : v = q := by omega
    have col : l = k := by omega
    subst v l
    exact .inl rfl
  exact ⟨rf,(ok.valueAgreement rd).trans ((congrArg p.writeValue rf).trans value)⟩

-- A direct local pack is the destination write. The remote path first
-- hands the staged word to the copy warp before that warp writes it.
-- The conclusion stops at the inspector, not the async proxy service.
theorem inputOrder (s : Fin 2) (q : Nat) (h : q < 64) (k i : Fin 4) :
    let u := m.load s q k
    let dst := m.rdma s q (weight k i)
    e.cause u (atSender m.layout s k i q) ∧ e.cause u dst ∧
    e.cause (m.initial s q k) dst ∧
    e.cause u ((m.channel s).tail.signal (q/2)) ∧
    ∀ r, e.cause u (inspectAt (m.channel s).forward r q) := by
  have ok := (m.channel s).ok
  have start := ok.programOrderCausal (m.packOrder s q h k i)
  have arrivedHere : e.cause (m.load s q k) (m.rdma s q (weight k i)) := by
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl|rfl
    · have seen := (m.stage k i).visible q (by rwa [size])
      have move := ok.causeTrans seen (ok.programOrderCausal (m.relay q h k i).copy)
      change e.cause ((m.buf k i).back.replace q) ((m.wire 0 k i).back.replace q) at move
      rw [(m.buf k i).writes q h,(m.wire 0 k i).writes q h] at move
      exact ok.causeTrans start move
    · exact start
  have posted := (m.land s k i q h).ordered ok
  rw [(m.wire s k i).writes q h] at posted
  refine ⟨start,arrivedHere,ok.causeTrans (m.input s q h k).2.2.2.1 arrivedHere,
    ok.causeTrans arrivedHere posted,?_⟩
  intro r
  have crossing := (m.cell s k i).inspectAfter r q (by rwa [size])
  rw [(m.wire s k i).writes q h] at crossing
  exact ok.causeTrans arrivedHere crossing

theorem transfer (s : Fin 2) (q : Nat) (h : q < 64) (k i : Fin 4) :
    p.writeValue (m.rdma s q (weight k i)) = p.writeValue (atSender m.layout s k i q) := by
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl|rfl
  · have got := (m.stage k i).current (m.cell 0 k i) q (by rwa [size])
    have value := (m.relay q h k i).value.trans got.2
    change p.writeValue ((m.wire 0 k i).back.replace q) =
      p.writeValue ((m.buf k i).back.replace q) at value
    rw [(m.wire 0 k i).writes q h,(m.buf k i).writes q h] at value
    exact value
  · rfl

theorem delivered (s : Fin 2) (q : Nat) (h : q < 64) (k i : Fin 4) :
    Exact p e (m.fetch s q (weight k i)) (m.rdma s q (weight k i)) ∧
    e.readValue (m.fetch s q (weight k i)) = Pack.octet (Sampled.src s q k).2 i.val := by
  obtain ⟨site,rd,addr⟩ := m.actual s q h k i
  have same : p.address (m.fetch s q (weight k i)) =
      p.address ((m.wire s k i).back.replace q) := by
    rw [(m.wire s k i).writes q h,m.dstAddr s q h]
    exact addr
  have read := payloadExact (m.cell s k i) 7 q (by rwa [size]) site rd same (m.view s q h k i)
  rw [(m.wire s k i).writes q h] at read
  refine ⟨read,read.2.trans ((m.transfer s q h k i).trans ?_)⟩
  rw [m.store s q h k i,(m.inputSource s q h k).2]

theorem word (s : Fin 2) (q : Nat) (h : q < 64) (k : Fin 4) :
    decode (fun i => e.readValue (m.fetch s q (weight k i))) = (Sampled.src s q k).2 :=
  (congrArg decode (funext fun i => (m.delivered s q h k i).2)).trans
    (Pack.word _ (tags s ⟨q,h⟩ k).1)

#assert_proof_axioms cell
#assert_proof_axioms stage
#assert_proof_axioms inputOrder
#assert_proof_axioms delivered
#assert_proof_axioms word

-- The same retained head protects every byte. An actual reader can
-- be a miss (inspection) or a hit (including its TMA service).
theorem returned (s : Fin 2) (q t : Nat) (older : q < t) (same : q%4 = t%4)
    (ht : t < 64) (r : Peer) {u : E} (read : (m.channel s).forward.actual r q u) :
    let c := m.channel s
    let issued := c.back.issue (Trace.creditAt t)
    let poll := c.back.poll t
    e.cause u issued ∧ p.release issued ∧ e.readsFrom poll = issued ∧ e.cause issued poll ∧
    ∀ k i, e.cause poll (m.rdma s t (weight k i)) ∧
      (s = 0 → e.cause poll (atSender m.layout s k i t)) := by
  let c := m.channel s
  let x := c.run
  have ok := c.ok
  obtain ⟨bound,head⟩ := Trace.previous (Sampled.samples s) t ht
  let j : Fin ((group s).rows 0).length := ⟨t,bound⟩
  have pos : ((group s).rows 0)[j].head ≠ 0 := by
    change ((group s).rows 0)[j].head = Trace.creditAt t at head
    unfold Trace.creditAt at head
    omega
  obtain ⟨rd,addr,acq,val,_⟩ := c.back.sampled 0 j pos
  rw [ok.valueAgreement rd] at val
  rcases c.back.writers _ (ok.rfIsWrite rd) ((ok.rfSameAddress rd).trans addr) with
    zero | ⟨g,hg,rf,total⟩
  · rw [zero,Nat.zero_mod] at val
    exact False.elim (pos val.symm)
  rw [total,Nat.mod_eq_of_lt (Nat.lt_trans (x.small g hg).2 (by decide))] at val
  have selected : g.2.1 = Trace.creditAt t := val.trans head
  have sync := ok.directSyncCausal rd (rf.symm ▸ c.back.released g hg) acq
    (rf.symm ▸ c.back.system g hg j.val)
  rw [rf] at sync
  have prior : e.cause u (c.back.issue g.2.1) := by
    let d := mapping c.forward c.back c.shared ok x.small
    have joined : Joins d := c.forward.join d rfl rfl x.valid
    have pub : Published d := fun z hz a =>
      ⟨c.shared.release a _ (x.valid z hz a),(c.shared.reads z hz a).2.2.2.1,c.shared.cta z hz a⟩
    have lt : q < g.2.1 := by rw [selected]; unfold Trace.creditAt; omega
    rcases read with mask|hit
    · exact beforeIssue d x.folded ok joined pub hg (r:=r) (.inl mask) lt
    obtain ⟨used,done⟩ := c.forward.complete ok r q u hit
    exact ok.causeTrans done (beforeIssue d x.folded ok joined pub hg (r:=r) (.inr ⟨used,rfl⟩) lt)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact selected ▸ prior
  · exact selected ▸ c.back.released g hg
  · exact rf.trans (congrArg c.back.issue selected)
  · exact selected ▸ sync
  intro k i
  constructor
  · have edge := ((m.wire s k i).back.sampled 0 j pos).2.2.2.2.follows ok
    rw [(m.wire s k i).poll,(m.wire s k i).writes j.val ht] at edge
    exact edge.1
  · rintro rfl
    have edge := ((m.buf k i).back.sampled 0 j pos).2.2.2.2.follows ok
    rw [(m.buf k i).poll,(m.buf k i).writes j.val ht] at edge
    exact edge.1

#assert_proof_axioms returned

theorem peerRead (q : Nat) (h : q < 64) (k i : Fin 4) :
    let load := (m.relay q h k i).read
    Exact p e load (m.layout.write (packed 0 q (weight k i))) ∧
    p.address load = m.layout.addr (0,staging q (weight k i)) ∧
    p.programOrder load (m.rdma 0 q (weight k i)) := by
  have read := (m.stage k i).current (m.cell 0 k i) q (by rwa [size])
  change Exact p e (m.relay q h k i).read ((m.buf k i).back.replace q) at read
  have addr := (m.relay q h k i).addr
  have after := (m.relay q h k i).copy
  have left := (m.buf k i).writes q h
  exact ⟨⟨read.1.trans left,read.2.trans (congrArg p.writeValue left)⟩,
    addr.trans ((congrArg p.address left).trans (m.srcAddr q h k i)),
    (congrArg (p.programOrder (m.relay q h k i).read) ((m.wire 0 k i).writes q h)).mp after⟩

theorem excludes (s : Fin 2) (q t : Nat) (hq : q < 64) (ht : t < 64)
    (ne : q ≠ t) (same : q % 4 = t % 4) (k i : Fin 4) :
    e.readsFrom (m.fetch s q (weight k i)) ≠ m.rdma s t (weight k i) := by
  rw [(m.delivered s q hq k i).1.1]
  have strict (u v : Nat) (a : u < v) (b : u%4 = v%4) (hv : v < 64) :
      m.rdma s u (weight k i) ≠ m.rdma s v (weight k i) := by
    have edge := (m.cell s k i).earlier u v a b (by rwa [size])
    rw [(m.wire s k i).writes u (by omega),(m.wire s k i).writes v hv] at edge
    intro eq
    change atDest m.layout s k i u = atDest m.layout s k i v at eq
    rw [eq] at edge
    exact (m.channel s).ok.causeIrrefl _ edge
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact strict q t lt same ht
  · exact Ne.symm (strict t q gt same.symm hq)

#assert_proof_axioms peerRead
#assert_proof_axioms excludes
end Context

end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Origin
