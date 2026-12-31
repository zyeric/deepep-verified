import TraceQueue

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Trace
open CommVerify.EventGraph Prehead Pack Check

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
  {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
  {L : Ledger e offers pc} {x : Origins p L false} {f : Frame x 7} {h : Flow f}

def raw (a : Sender x) (s : Fin 2) (t b : Nat) := p.writeValue (a.init s t b)

-- Bind only admission, independent input arrays and launch parameters.
-- No payload read result, reads-from, or output value is supplied.
structure Inputs (src : Bank) (a : Sender x) (o : Ordinary h) : Prop where
  origin : ∀ s q, q < 64 → a.token s q = q
  tag : ∀ s t, t < 64 → decode (fun i => raw a s t (Nvl.low i).val) = mark 0 (tok ids ids) (s,t)
  bits : ∀ s t, t < 64 → mask (raw a s t) = 128
  table : ∀ s t, t < 64 → ∀ k, src s t k = (raw a s t (1544+k.val),raw a s t (1548+k.val))
  dst : o.dst = 1
  count : o.count = 2
  offsets : f.base = base

variable {src : Bank} {a : Sender x} {o : Ordinary h} {us : List Extra} {rs : List Record}

def packWord (a : Sender x) (s : Fin 2) (q : Nat) (k : Fin 4) (w : Bool) :=
  decode (fun i => p.writeValue ((a.path s (top k i w)).put q))

theorem encoded (a : Sender x) {s : Fin 2} {q : Nat} (lt : q < (x.m s).count) (k : Fin 4) (w : Bool) :
    packWord a s q k w = a.input s q ((if w then 1548 else 1544)+k.val) % 4294967296 := by
  refine Eq.trans (congrArg decode (funext fun i => ?_)) (topWord s (a.input s q) k w)
  let b := top k i w
  have path := (a.path s b).arrival ((x.z s).cells (x.offset s b)) q lt
  exact path.symm.trans (a.packedByte s q lt b)

structure Column (a : Sender x) (o : Ordinary h) (j : Nat) (k : Fin 4) (v : Probe) : Prop where
  sent : v.sent = packWord a (which L 7 j).1 (which L 7 j).2 k false
  sw : v.sw = packWord a (which L 7 j).1 (which L 7 j).2 k true
  arrived : v.arrived = operand e o.load j k false
  aw : v.aw = operand e o.load j k true
  mapped : v.localId = p.writeValue (o.out.write j (key k false))
  filtered : v.filtered = p.writeValue (o.out.write j (key k true))
  id : v.seen = e.readValue (o.out.read (f.row j) (key k false))
  bits : v.bits = e.readValue (o.out.read (f.row j) (key k true))
  nvl : 4 ≤ j → v.aw ≠ a.row 7 (j-4) (1548+k.val)
  rdma : 4 ≤ (which L 7 j).2 → v.aw ≠ a.input (which L 7 j).1 ((which L 7 j).2-4) (1548+k.val)

theorem column (input : Inputs src a o) (proof : o.Complete a)
    (j : Nat) (hj : j < (L.jobs 7).length) (u : Extra)
    (check : item src (L.jobs 7) j (which L 7 j) u)
    (bounds : ∀ i, i < (L.jobs 7).length → (which L 7 i).2 < 64)
    (k : Fin 4) : Column a o j k (u.slot k) := by
  obtain ⟨lt,token,_,_,_,_,_,_,_,_,slots⟩ := check
  obtain ⟨rank,ok,eq,rd,nv⟩ := slots k
  have source (s : Fin 2) (q : Nat) (bound : q < 64) :
      src s q k = (a.input s q (1544+k.val),a.input s q (1548+k.val)) := by
    rw [input.table _ _ bound]
    simp only [Sender.input,input.origin _ _ bound,raw]
  rw [token,source _ _ lt] at eq
  have id : (u.slot k).id = a.row 7 j (1544+k.val) := congrArg Prod.fst eq
  have w : (u.slot k).w = a.row 7 j (1548+k.val) := congrArg Prod.snd eq
  have loc : (u.slot k).rank = 8*o.dst.val+(7 : Peer).val := by rw [rank,input.dst]; rfl
  obtain ⟨i,b⟩ := Probe.compare a o proof j hj k _ ok loc input.count id w
  have wi := (proof.scalar j hj (key k false)).2
  have wb := (proof.scalar j hj (key k true)).2
  have valid : Legal false (a.row 7 j) := a.legal _ _ (Sender.range x 7 j hj)
  have small := Nat.mod_eq_of_lt (valid.2.2 rfl k k.isLt).2
  simp only [Probe.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,sent⟩,sw⟩,got⟩,gw⟩,_⟩,_⟩,_⟩,si⟩,sb⟩ := ok
  refine ⟨?_,?_,?_,?_,si.symm.trans (i.trans wi),sb.symm.trans (b.trans wb),i,b,?_,?_⟩
  · rw [encoded a (Sender.range x 7 j hj)]; exact sent.trans (congrArg (· % 4294967296) id)
  · rw [encoded a (Sender.range x 7 j hj)]; exact sw.trans (w.trans small.symm)
  · rw [o.unpack a j hj k false]; exact got.trans (sent.trans (congrArg (· % 4294967296) id))
  · rw [o.unpack a j hj k true]; exact gw.trans (sw.trans (w.trans small.symm))
  · intro wrap
    have prev := nv wrap
    change (u.slot k).aw ≠ (src (which L 7 (j-4)).1 (which L 7 (j-4)).2 k).2 at prev
    rw [source _ _ (bounds _ (by omega))] at prev
    exact prev
  · intro wrap
    have prev := rd wrap
    rw [source _ _ (by omega)] at prev
    exact prev

-- When a recorded poll is identified with this event, its credit source
-- and the transfer to every field of the new ticket follow from the queue.
structure Credit (o : Ordinary h) (j : Nat) (r : Record) : Prop where
  tail : e.readValue (f.a.queue.observe j) = r.tail →
    ∃ k, e.readsFrom (f.a.queue.observe j) = f.a.queue.signal k ∧
      f.a.queue.upto k = r.tail ∧ p.release (f.a.queue.signal k) ∧ f.a.queue.batch j ≤ k
  head : 4 ≤ j → e.readValue (f.a.queue.poll j) = r.head →
    e.readsFrom (f.a.queue.poll j) = f.a.queue.ack r.head ∧
    p.release (f.a.queue.ack r.head) ∧
    e.cause (f.a.queue.ack r.head) (f.a.queue.poll j) ∧
    ∀ u, o.Use (j-4) u → e.cause u (f.a.queue.ack r.head) ∧
      ∀ b, e.cause u ((f.wire b).slot.put j)

theorem credit (proof : o.Complete a) (j : Nat) (hj : j < (L.jobs 7).length) (r : Record) :
    Credit o j r := by
  constructor
  · intro vt
    let q := f.a.queue
    obtain ⟨rd,eq,_,past⟩ := q.acquire j hj
    have stored := f.ok.valueAgreement rd
    rcases q.published _ (f.ok.rfIsWrite rd) ((f.ok.rfSameAddress rd).trans eq) with
      zero | ⟨k,rf,v,rel⟩
    · rw [stored,zero] at past
      omega
    rw [v] at stored
    rw [rf] at rel
    exact ⟨k,rf,stored.symm.trans vt,rel,q.locate j hj k (stored ▸ past)⟩
  · intro wrap vh
    obtain ⟨k,paid,le,room,rf,val,rel,edge⟩ := f.a.queue.funded f.ok j wrap hj
    rw [← vh,val]
    refine ⟨rf,rel,edge,?_⟩
    intro u used
    have safe := proof.retired (j-4) (by omega) u used
    exact ⟨safe.1 k (by omega) paid (by omega),safe.2 j (by omega) (by omega) hj⟩

structure Agreement (a : Sender x) (o : Ordinary h) (j : Nat) (r : Record) (u : Extra) : Prop where
  position : r.row = f.row j
  original : u.token = a.token (which L 7 j).1 (which L 7 j).2
  route : u.sender = (which L 7 j).1.val ∧ u.sentMask = mask (a.row 7 j)
  metadata : u.outSource = decode (fun i => e.readValue (o.out.read (f.row j) (rankKey i))) ∧
    u.outMask = decode (fun i => e.readValue (o.out.read (f.row j) (maskKey i)))
  participated : u.seenMask = 128 ∧ u.lanes = 15 ∧ u.joined = 4294967295
  sent : u.sentTag = incoming x 7 j
  markers : r.first = outgoing h j ∧ r.second = outgoing h j ∧
    r.results = List.replicate 4 (outgoing h j)
  noStaleNVL : 4 ≤ j → outgoing h j ≠ mark 0 (tok ids ids) (which L 7 (j-4))
  noStaleRDMA : 4 ≤ (which L 7 j).2 → outgoing h j ≠
    mark 0 (tok ids ids) ((which L 7 j).1,(which L 7 j).2-4)
  topk : ∀ k, Column a o j k (u.slot k)
  reuse : Credit o j r

def Meets (src : Bank) (js : Jobs) (rs : List Record) (us : List Extra) :=
  ∀ {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
    {offers : Fin 2 → Peer → Offers} {pc : Fin 2 → Peer → Lane → Nat → E}
    {L : Ledger e offers pc} {x : Origins p L false} {f : Frame x 7} {h : Flow f}
    (a : Sender x) (o : Ordinary h), Inputs src a o → e.cause h.snap.finish h.snap.start →
    L.jobs 7 = js → o.Complete a ∧ ∀ j, j < (L.jobs 7).length →
      ∃ r u, rs[j]? = some r ∧ us[j]? = some u ∧ Agreement a o j r u

theorem replay {js : Jobs} (valid : Check.valid 0 ids ids base js rs)
    (seq : sequenced src js us) : Meets src js rs us := by
  intro E A p e offers pc L x f h a o input api jobs
  subst js
  have proof := o.close a api
  have atRow (j : Nat) (hj : j < (L.jobs 7).length) : (L.jobs 7)[j] = which L 7 j := by
    simp [which,List.getElem?_eq_getElem hj]
  have checked (j : Nat) (hj : j < (L.jobs 7).length) :=
    (show item src (L.jobs 7) j (which L 7 j) (us[j]'(seq.1 ▸ hj)) by
      rw [← atRow _ hj]
      exact row seq j hj)
  have bounds (j : Nat) (hj : j < (L.jobs 7).length) := (checked j hj).1
  have packed (j : Nat) (hj : j < (L.jobs 7).length) :
      incoming x 7 j = mark 0 (tok ids ids) (L.jobs 7)[j] := by
    rw [marker a 7 j hj,atRow _ hj]
    simp only [Sender.row,Sender.input,input.origin _ _ (bounds j hj)]
    exact input.tag _ _ (bounds j hj)
  have linked := (Nvl.bind inject valid h api rfl input.offsets packed).2
  refine ⟨proof,?_⟩
  intro j hj
  obtain ⟨r,atR,pos,first,second,all,nv,rd⟩ := linked j hj
  let u := us[j]'(seq.1 ▸ hj)
  have v : item src (L.jobs 7) j (which L 7 j) u := checked j hj
  obtain ⟨lt,tok,source,tag,sentMask,seen,os,om,lanes,joined,_⟩ := v
  have ma : 128 = mask (a.row 7 j) := by
    change 128 = mask (raw a (which L 7 j).1 (a.token (which L 7 j).1 (which L 7 j).2))
    rw [input.origin _ _ lt]
    exact (input.bits _ _ lt).symm
  obtain ⟨i,w⟩ := proof.metadata j hj
  rw [atRow _ hj] at rd
  refine ⟨r,u,atR,List.getElem?_eq_getElem (seq.1 ▸ hj),pos,
    tok.trans (input.origin _ _ lt).symm,⟨source,sentMask.trans ma⟩,
    ⟨os.trans (source.trans i.symm),om.trans (sentMask.trans (ma.trans w.symm))⟩,
    ⟨seen.trans sentMask,lanes,joined⟩,?_,⟨first,second,all⟩,?_,rd,
    column input proof j hj u (checked j hj) bounds,credit proof j hj r⟩
  · rw [packed _ hj,atRow _ hj]
    exact tag
  · intro wrap
    rw [← atRow _ (by omega : j-4 < (L.jobs 7).length)]
    exact nv wrap

-- No sampled read identity is needed for field/marker comparison.
-- Identifying queue sites additionally discharges the conditional
-- credit premises and gives both exact publication identities.
structure History (o : Ordinary h) (s : Sites p e rs) : Prop where
  tail : ∀ j, j < rs.length →
    e.readsFrom (s.observe j) = s.signal (j/2) ∧ p.release (s.signal (j/2)) ∧
    e.cause (s.signal (j/2)) (s.observe j)
  refund : ∀ j, 4 ≤ j → j < rs.length →
    e.readsFrom (s.poll j) = s.ack (creditAt j) ∧ p.release (s.ack (creditAt j)) ∧
    e.cause (s.ack (creditAt j)) (s.poll j) ∧
    ∀ u, o.Use (j-4) u → e.cause u (s.ack (creditAt j)) ∧
      ∀ b, e.cause u ((f.wire b).slot.put j)

theorem chain {bs : List Batch} (proof : o.Complete a) (b : batched (L.jobs 7) bs rs)
    (s : Sites p e rs) (link : f.a.queue = queue b s) : History o s := by
  refine ⟨tailSource b s f.ok,?_⟩
  intro j wrap hj
  obtain ⟨rf,rel,sync⟩ := headSource b s f.ok j wrap hj
  refine ⟨rf,rel,sync,?_⟩
  intro u used
  have extent := b.1
  have safe := proof.retired (j-4) (by omega) u used
  refine ⟨?_,safe.2 j (by omega) (by omega) (by omega)⟩
  have retired := safe.1
  unfold Slot.Retired at retired
  rw [link] at retired
  have h₁ : j-4 < creditAt j := by unfold creditAt; omega
  have h₂ : refund rs.length (creditAt j) := by unfold refund creditAt; omega
  exact retired (creditAt j) h₁ h₂ (by unfold creditAt; omega)

-- Both observed sender FIFOs also have two-ticket credit increments.
-- Verify this from the selected admission records, independently of NVL.
def retained (hs : List Nat) :=
  hs.length = 64 ∧ ∀ z ∈ hs.zipIdx, z.1 = creditAt z.2

instance (hs : List Nat) : Decidable (retained hs) := by unfold retained; infer_instance

theorem previous {hs : List Nat} (test : retained hs) (q : Nat) (lt : q < 64) :
    ∃ valid : q < ((columnsOf hs).rows 0).length,
      ((columnsOf hs).rows 0)[q].head = creditAt q := by
  have bound : q < hs.length := by rw [test.1]; exact lt
  have value := test.2 (hs[q],q) (List.mem_iff_getElem?.mpr ⟨q,by
    rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_zipIdx,Nat.zero_add]⟩)
  refine ⟨by simp [columnsOf,bound],?_⟩
  simpa [columnsOf] using value

def Returned (x : Origins p L false) :=
  ∀ s q, 4 ≤ q → q < 64 →
    let t := x.back s
    e.readsFrom (t.poll q) = t.issue (creditAt q) ∧ p.release (t.issue (creditAt q)) ∧
    e.cause (t.issue (creditAt q)) (t.poll q) ∧
    ∃ g ∈ x.xs s, g.2.1 = creditAt q ∧ ∀ r, ∃ k, x.ops s g r = some k ∧ creditAt q ≤ k ∧ k ≤ q

theorem returned {hs : Fin 2 → List Nat} (tested : ∀ s, retained (hs s))
    (same : ∀ s, x.m s = columnsOf (hs s)) : Returned x := by
  intro s q wrap lt
  let t := x.back s
  let run := (x.z s).x
  have prev : ∃ valid : q < ((x.m s).rows 0).length,
      ((x.m s).rows 0)[q].head = creditAt q := by
    rw [same s]
    exact previous (tested s) q lt
  obtain ⟨bound,seen⟩ := prev
  let j : Fin ((x.m s).rows 0).length := ⟨q,bound⟩
  have h : ((x.m s).rows 0)[j].head = creditAt q := seen
  have pos : ((x.m s).rows 0)[j].head ≠ 0 := by rw [h]; unfold creditAt; omega
  obtain ⟨rd,addr,acq,val,_⟩ := t.sampled 0 j pos
  rw [run.ok.valueAgreement rd] at val
  rcases t.writers _ (run.ok.rfIsWrite rd) ((run.ok.rfSameAddress rd).trans addr) with
    zero | ⟨g,hg,rf,total⟩
  · rw [zero,Nat.zero_mod] at val; exact False.elim (pos val.symm)
  rw [total,Nat.mod_eq_of_lt (Nat.lt_trans (run.small g hg).2 (by decide))] at val
  have sync := run.ok.directSyncCausal rd (rf.symm ▸ t.released g hg) acq
    (rf.symm ▸ t.system g hg j.val)
  rw [rf] at sync
  have eq := val.trans h
  refine ⟨rf.trans (congrArg t.issue eq),eq ▸ t.released g hg,?_,g,hg,eq,?_⟩
  · rw [← eq]; exact sync
  intro r
  rw [← eq]
  exact (x.z s).closeStream.active g hg r j val.symm

#assert_proof_axioms returned

-- The instantiated theorem consumes the ledger built by Device.build.
-- No caller supplies a permutation, list of jobs, or phase ordinals.
def Attribution {l r : List Ranges} {rows : Device.Rows} (pair : Device.Checked l r rows)
    (src : Bank) (rs : List Record) (us : List Extra) {bs : List Batch}
    (groups : batched (Device.jobs rows 7) bs rs) (heads : Fin 2 → List Nat) :=
  ∀ {E A : Type} {p : Program E A Nat} {e : Execution E Nat}
    {pc : Fin 2 → Peer → Lane → Nat → E} (events : Device.Transfers e pc rows false)
    {x : Origins p (Device.build pair events) false} {f : Frame x 7} {h : Flow f}
    (a : Sender x) (o : Ordinary h), Inputs src a o → e.cause h.snap.finish h.snap.start →
      let ledger := Device.build pair events
      o.Complete a ∧
      ((∀ s, x.m s = columnsOf (heads s)) → Returned x) ∧
      (∀ s : Sites p e rs, f.a.queue = queue groups s → History o s) ∧
      (∀ j, j < (Device.jobs rows 7).length →
        ∃ r u, rs[j]? = some r ∧ us[j]? = some u ∧ Agreement a o j r u) ∧
      ∀ peer (g : Fin (Device.log rows peer).length), let v := (Device.log rows peer)[g]
        ledger.generation v.src peer v.ticket = v.ordinal ∧
        ledger.observed v.src peer v.ticket = v.ordinal ∧ Device.recorded peer v g.val

theorem attach {l r : List Ranges} {rows : Device.Rows} (pair : Device.Checked l r rows)
    {bs : List Batch} (groups : batched (Device.jobs rows 7) bs rs)
    {heads : Fin 2 → List Nat} (samples : ∀ s, retained (heads s))
    (matched : Meets src (Device.jobs rows 7) rs us) : Attribution pair src rs us groups heads := by
  intro E A p e pc events x f h a o inputs api
  obtain ⟨proof,link⟩ := matched a o inputs api rfl
  exact ⟨proof,returned samples,fun s eq => chain proof groups s eq,link,
    Device.generation pair (Device.build pair events) rfl⟩

#assert_proof_axioms chain
#assert_proof_axioms attach
#assert_proof_axioms credit
#assert_proof_axioms column
#assert_proof_axioms replay
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Trace
