import FusionTransit
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Plan

def fromInput (t : Plan) (s : Fin 2) (q : Nat) (c : Col) :=
  Ev.read (.input s c) q (t.host s q) (srcLane s q c)
def packedAt (s : Fin 2) (q : Nat) (c : Col) :=
  if s = 0 then Ev.write (.stage c) q else Ev.write (.wire s c) q
def consume (j : Nat) (k : Sink.Key) := Ev.read (.result k) j 2000002 0

-- Same expression as hopper-active-v1/check.py outputs, including
-- the marker in place of word zero. Full arrays are checked there.
def archiveWord (rank q w : Nat) :=
  if w = 0 then 0x3f000000 + 4096 + 128*(1+rank) + q
  else 0x40000000 ||| (rank <<< 17) ||| (q <<< 9) ||| w

theorem xPayload (s : Fin 2) (q : Nat) (hq : q < 64) (w : Fin 384) :
    let c := (Use.x w).col
    raw s q c = payload s q c ∧ payload s q c < 4294967296 ∧
    payload s q c = archiveWord (8*s.val) q w.val := by
  have below : w.val < 384 := w.isLt
  refine ⟨by simp [raw,Use.col,show ¬386 ≤ w.val by omega],?_,?_⟩
  · simp [payload,Use.col,below]
    split <;> omega
  simp [payload,Use.col,below,archiveWord]
  split
  · omega
  rw [Nat.or_assoc,Nat.or_assoc,
    ← Nat.shiftLeft_add_eq_or_of_lt (show w.val < 2^9 by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show (q <<< 9) + w.val < 2^17 by
       rw [Nat.shiftLeft_eq];omega),
    show (1073741824 : Nat) = 1 <<< 30 by decide,
    ← Nat.shiftLeft_add_eq_or_of_lt (i:=30) (a:=1)
      (show ((8*s.val) <<< 17) + ((q <<< 9) + w.val) < 2^30 by
       simp only [Nat.shiftLeft_eq];omega)]
  simp only [Nat.shiftLeft_eq]
  omega

theorem idPayload (s : Fin 2) (q : Nat) (k : Fin 4) :
    let c := (Use.idx k).col
    let a := (src s q k).1
    raw s q c = a ∧ payload s q c = a%4294967296 := by
  simp [raw,payload,Use.col,Nat.mod_eq_of_lt k.isLt,show 386+k.val < 390 by omega]
    <;> repeat' first | rfl | omega | split

theorem weightPayload (s : Fin 2) (q : Nat) (k : Fin 4) :
    let c := (Use.wt k).col
    let a := (src s q k).2
    raw s q c = a ∧ payload s q c = a := by
  have ix : (390+k.val-386)%4 = k.val := by omega
  simp [raw,payload,Use.col,ix,show 390+k.val < 394 by omega]
    <;> repeat' first | rfl | omega | split

theorem narrowID (v : Nat) (ok : Pack.admissible v) :
    let low := ((BitVec.ofNat 64 v).setWidth 32).toNat
    low = v%4294967296 ∧ ((BitVec.ofNat 32 low).signExtend 64).toNat = v := by
  have low : ((BitVec.ofNat 64 v).setWidth 32).toNat = v%4294967296 := by
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)
  refine ⟨low,?_⟩
  rw [low,Image.Payload.fromWire _ (Nat.mod_lt _ (by decide)),Pack.cast v ok]

def SourceInput (t : Plan) (slots : List Nat) (s : Fin 2) (q : Nat) (c : Col) :=
  let p := t.program slots
  let x := t.run slots
  let u := t.fromInput s q c
  let w := packedAt s q c
  p.access u = .read ∧ Exact p x u (.write (.input s c) q) ∧
  x.readValue u = raw s q c ∧ p.access w = .write ∧ x.cause u w ∧
  p.writeValue w = payload s q c ∧ p.writeValue w = t.bits (.wire s c) q

theorem sourceInput (t : Plan) (slots : List Nat) (s : Fin 2) (q : Nat) (hq : q < 64)
    (c : Col) (col : c.val < 384 ∨ 386 ≤ c.val ∧ c.val < 394) :
    t.SourceInput slots s q c := by
  refine ⟨t.typed (.input s q c hq col),⟨rfl,rfl⟩,rfl,?_⟩
  unfold packedAt
  split
  · subst s
    exact ⟨t.write hq,show t.host 0 q < t.host 0 q+3 by omega,rfl,rfl⟩
  · exact ⟨t.write hq,show t.host s q < t.host s q+13 by omega,rfl,rfl⟩

def XWords (t : Plan) (slots : List Nat) (j : Nat) (z : Row) (w : Fin 384) :=
  let s := t.owner j
  let q := t.q j
  let c := (Use.x w).col
  let x := t.run slots
  let u := x.readValue (t.fromInput s q c)
  u = payload s q c ∧ (BitVec.ofNat 32 u).toNat = u ∧
  x.readValue (consume j (.x w)) = u ∧ u = Four.xword z w.val ∧
  u = archiveWord (8*s.val) q w.val

def TopFields (t : Plan) (slots : List Nat) (j : Nat) (v : Pack.Probe) (k : Fin 4) :=
  let s := t.owner j
  let q := t.q j
  let c := (Use.idx k).col
  let w := (Use.wt k).col
  let x := t.run slots
  let i := x.readValue (t.fromInput s q c)
  let a := x.readValue (t.fromInput s q w)
  let id := x.readValue (consume j (.id k))
  let bits := x.readValue (consume j (.wt k))
  (i,a) = src s q k ∧ (i,a) = (v.id,v.w) ∧ Pack.admissible i ∧
  (payload s q c,payload s q w) = (v.sent,v.sw) ∧
  ((BitVec.ofNat 64 i).setWidth 32).toNat = v.sent ∧
  ((BitVec.ofNat 32 v.sent).signExtend 64).toNat = i ∧
  (BitVec.ofNat 32 a).toNat = v.sw ∧
  (x.readValue (t.load j (.idx k)),x.readValue (t.load j (.wt k))) = (v.arrived,v.aw) ∧
  (id,bits) = transform v.arrived v.aw ∧ (id,bits) = (v.localId,v.filtered) ∧
  (id,bits) = (v.seen,v.bits) ∧
  (Pack.signed id,bits) = Pack.spec 30 2 (Pack.signed i) a

def Output (t : Plan) (slots : List Nat) (j : Nat) (z : Row) (k : Sink.Key) :=
  let p := t.program slots
  let x := t.run slots
  let u := consume j k
  let w := Ev.write (.result k) j
  Sink.site k ∈ actual.outputs ∧
  p.access u = .read ∧ p.access w = .write ∧
  (∀ y, p.access y = .write → p.address y = p.address u → y = w) ∧
  Exact p x u w ∧ x.readValue u = Sink.expected z k ∧
  x.cause w (t.waitAt true j) ∧ x.cause (t.waitAt true j) (.cut 2000001 1024) ∧
  x.cause (.cut 2000001 1024) u

def Markers (t : Plan) (slots : List Nat) (j : Nat) (z : Row) (e : Extra) (r : Check.Record) :=
  let x := t.run slots
  let v := x.readValue (consume j (.x 0))
  r.row = z.target ∧ e.token = t.q j ∧ e.sender = (t.owner j).val ∧
  e.sentTag = v ∧ v = z.tag ∧ r.first = v ∧ r.second = v ∧ r.results = [v,v,v,v] ∧
  e.outSource = e.sender ∧ e.outMask = e.sentMask ∧ e.seenMask = e.sentMask ∧
  ∀ l, x.readValue (t.load j (.header l 0)) = e.outSource ∧
    x.readValue (t.load j (.header l 1)) = e.outMask

end Plan

structure Path (t : Plan) (d : LedgerData) (rs : List Row) (slots : List Nat) : Prop where
  size : rs.length = 128
  count : d.scalar.length = 128
  input : ∀ s q, q < 64 → ∀ c : Col, (c.val < 384 ∨ 386 ≤ c.val ∧ c.val < 394) →
    t.SourceInput slots s q c
  once : ∀ i j : Sink.Ticket rs, rs[i].target = rs[j].target → i = j
  scatter : ∀ i j : Sink.Ticket rs, ∀ k l b a, b < Sink.width k → a < Sink.width l →
    (Sink.site k).op = (Sink.site l).op →
    Sink.byte rs[i].target k+b = Sink.byte rs[j].target l+a → i = j ∧ k = l ∧ b = a
  output : ∀ j : Sink.Ticket rs, ∀ k, t.Output slots j rs[j] k
  xword : ∀ j : Sink.Ticket rs, ∀ w, t.XWords slots j rs[j] w
  topk : ∀ j : Sink.Ticket rs, ∀ k, t.TopFields slots j
    ((d.scalar[j.val]'(by rw [count,← size]; exact j.isLt)).slot k) k

  snapshots : d.snap.length = 128
  markers : ∀ j : Sink.Ticket rs, t.Markers slots j rs[j]
    (d.scalar[j.val]'(by rw [count,← size]; exact j.isLt))
    (d.snap[j.val]'(by rw [snapshots,← size]; exact j.isLt))

namespace Plan.Valid
variable {t : Plan} {d : LedgerData} {rs : List Row} (h : t.Valid d rs)
include h

theorem injectTarget (i j : Sink.Ticket rs) (eq : rs[i].target = rs[j].target) : i = j := by
  obtain ⟨bi,li,_,_,ri,_⟩ := h.identity i (h.ledger.size ▸ i.isLt)
  obtain ⟨bj,lj,_,_,rj,_⟩ := h.identity j (h.ledger.size ▸ j.isLt)
  simp only [Fin.getElem_fin,ri,rj] at eq
  have owner : t.owner i = t.owner j := Fin.ext (by omega)
  have token : t.q i = t.q j := by omega
  apply Fin.ext
  rw [owner,token,lj] at li
  exact li.symm

theorem xBits (slots : List Nat) (j : Sink.Ticket rs) (w : Fin 384) :
    t.XWords slots j rs[j] w := by
  obtain ⟨q,_,owner,token,_,tag,_⟩ := h.identity j (h.ledger.size ▸ j.isLt)
  obtain ⟨rawEq,bound,word⟩ := xPayload (t.owner j) (t.q j) q w
  rw [← rawEq] at bound
  refine ⟨rawEq,Nat.mod_eq_of_lt bound,rawEq.symm,?_,rawEq.trans word⟩
  refine rawEq.trans ?_
  simp [Four.xword,payload,Use.col,w.isLt,owner,token,tag]

theorem measuredPair (slots : List Nat) (j : Sink.Ticket rs) (k : Fin 4) :
    t.TopFields slots j
      ((d.scalar[j.val]'(by rw [← h.ledger.validFields.1,h.ledger.whole]; exact h.ledger.size ▸ j.isLt)).slot k) k := by
  have hj : j.val < 128 := h.ledger.size ▸ j.isLt
  have hg : j.val < (jobs d.measured 7).length := by rw [h.ledger.whole];exact hj
  have observed := h.ledger.fields j j.isLt hg k
  have recd := Trace.row h.ledger.validFields j hg
  rw [(h.job 7 j hg).2.2] at recd
  obtain ⟨_,tok,_,_,_,_,_,_,_,_,cols⟩ := recd
  obtain ⟨_,pass,row,_,_⟩ := cols k
  rw [tok] at row
  simp only [Pack.Probe.check,Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,width⟩,sent⟩,sw⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := pass
  obtain ⟨id,wt⟩ := Prod.mk.inj row
  obtain ⟨arrived,localVal,readback,_⟩ := observed
  rw [h.producer j hj,(h.identity j hj).2.2.2.1] at arrived
  rw [id] at sent
  rw [wt] at sw width
  let s := t.owner j
  let q := t.q j
  let field := src s q k
  have admit : Pack.admissible field.1 := Image.Payload.signed s ⟨q,(h.identity j hj).1⟩ k
  obtain ⟨rawI,wireI⟩ := idPayload s q k
  obtain ⟨rawW,wireW⟩ := weightPayload s q k
  have low := narrowID field.1 admit
  have spec : (Pack.signed (t.pair j k).1,(t.pair j k).2) =
      Pack.spec 30 2 (Pack.signed field.1) field.2 := by
    unfold pair dataAt transform
    rw [wireI,wireW,Pack.cast _ admit]
    exact Pack.signedResult _ _ _ _ (by decide) admit
  have both : (payload s q (Use.idx k).col,payload s q (Use.wt k).col) =
      (field.1%4294967296,field.2) := Prod.ext wireI wireW
  have val := congrArg (fun p : Nat × Nat => transform p.1 p.2) (both.trans arrived.symm)
  have sentI := low.1.trans sent.symm
  have wtId : (BitVec.ofNat 32 field.2).toNat = field.2 := Nat.mod_eq_of_lt (of_decide_eq_true width)
  have source : (raw s q (Use.idx k).col,raw s q (Use.wt k).col) = field := Prod.ext rawI rawW
  refine ⟨source,source.trans row.symm,?_,
    Prod.ext (wireI.trans sent.symm) (wireW.trans sw.symm),?_,?_,?_,
    both.trans arrived.symm,val,val.trans localVal,
    (val.trans localVal).trans readback,?_⟩
  · change Pack.admissible (raw s q (Use.idx k).col)
    rw [rawI];exact admit
  · exact (congrArg (fun n => ((BitVec.ofNat 64 n).setWidth 32).toNat) rawI).trans sentI
  · exact (congrArg (fun n => ((BitVec.ofNat 32 n).signExtend 64).toNat) sentI.symm).trans
      (low.2.trans rawI.symm)
  · exact (congrArg (fun n => (BitVec.ofNat 32 n).toNat) rawW).trans (wtId.trans sw.symm)
  · refine spec.trans ?_
    change _ = Pack.spec 30 2 (Pack.signed (raw s q (Use.idx k).col)) (raw s q (Use.wt k).col)
    rw [rawI,rawW]

theorem resultAt (slots : List Nat) (j : Sink.Ticket rs) (k : Sink.Key) :
    t.Output slots j rs[j] k := by
  have hj : j.val < 128 := h.ledger.size ▸ j.isLt
  have hg : j.val < (jobs d.measured 7).length := by rw [h.ledger.whole];exact hj
  refine ⟨(Sink.present k).1,t.typed (.final j k hj),t.write hj,?_,⟨rfl,rfl⟩,?_,?_,?_,
    (h.consistent slots).programOrderCausal (Local.user j k hj)⟩
  · intro y wr addr
    rcases t.written wr with ⟨_,_,rfl,_⟩|⟨b,i,rfl,_⟩
    · cases addr
    have eq : b = .result k := (Prod.mk.inj addr).1
    subst b
    exact congrArg (Ev.write (.result k)) (show i = j.val from (Prod.mk.inj addr).2)
  · have pairEq (a : Fin 4) : t.pair j a =
        (Sink.expected rs[j] (.id a),Sink.expected rs[j] (.wt a)) := by
      have readback := (h.measuredPair slots j a).2.2.2.2.2.2.2.2.2.2.1
      exact readback.trans (h.ledger.fields j j.isLt hg a).2.2.2
    cases k with
    | x w =>
      have x := h.xBits slots j w
      exact x.2.2.1.trans x.2.2.2.1
    | id a => exact congrArg Prod.fst (pairEq a)
    | wt a => exact congrArg Prod.snd (pairEq a)
  · change t.r j + Sink.writeAt k < t.r j + 80
    have := Sink.rangeAt k
    omega
  · change t.r j + 80 < 2000001
    obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := h.control j hj
    omega

theorem measuredMarkers (slots : List Nat) (j : Sink.Ticket rs) :
    t.Markers slots j rs[j]
      (d.scalar[j.val]'(by rw [← h.ledger.validFields.1,h.ledger.whole]; exact h.ledger.size ▸ j.isLt))
      (d.snap[j.val]'(by rw [← h.ledger.validX.2.1,h.ledger.whole]; exact h.ledger.size ▸ j.isLt)) := by
  have hj : j.val < 128 := h.ledger.size ▸ j.isLt
  have hg : j.val < (jobs d.measured 7).length := by rw [h.ledger.whole];exact hj
  obtain ⟨_,token,sender,tag,mask,seen,srcOut,maskOut,_⟩ :=
    Trace.row h.ledger.validFields j hg
  obtain ⟨_,_,_,target,_,_,first⟩ := h.ledger.atTicket j j.isLt hg
  obtain ⟨_,_,_,_,_,second,results,_⟩ := h.ledger.controls j j.isLt hg
  obtain ⟨_,_,_,_,_,_,_,_,_,refTag,_⟩ := Check.each h.ledger.validX j hg
  rw [(h.job 7 j hg).2.2] at token sender
  have val : (t.run slots).readValue (consume j (.x 0)) = rs[j].tag := by
    have x := h.xBits slots j 0
    exact x.2.2.1.trans x.2.2.2.1
  have fst := first.symm.trans val.symm
  refine ⟨target.symm,token,sender,tag.trans (refTag.symm.trans fst),val,fst,
    second.symm.trans val.symm,?_,srcOut,maskOut,seen,fun l => ?_⟩
  · rw [val];exact results
  · exact ⟨(srcOut.trans sender).symm,(maskOut.trans mask).symm⟩

theorem path (slots : List Nat) : Path t d rs slots where
  size := h.ledger.size
  count := h.ledger.validFields.1.symm.trans h.ledger.whole
  input := t.sourceInput slots
  once := h.injectTarget
  scatter := by
    intro i j k l b a hi hj op addr
    obtain ⟨targets,key,off⟩ := Sink.noAlias hi hj op addr
    exact ⟨h.injectTarget i j targets,key,off⟩
  output := h.resultAt slots
  xword := h.xBits slots
  topk := h.measuredPair slots
  snapshots := h.ledger.validX.2.1.symm.trans h.ledger.whole
  markers := h.measuredMarkers slots

#assert_proof_axioms narrowID
#assert_proof_axioms path
end Plan.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Fused
