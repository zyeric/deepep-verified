import DStrong

/-! At an arbitrary completed supplied graph, locate the immediate
previous generation on each ring. The RDMA ticket names a source and
may have several readers. The peer index names a single reader and
can come from either source. Both old rows must use this graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Retry
open Q1.Progress.Evening (Provider)
open CommVerify.DeepEP.Normal (Use F XWord)
open Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {p : Provider v n} {done : v.Finished n} (q : Supplied u fit p done)

def Audited (x : Direct.Row v d n) :=
  EveningC.Audit p.cold (u.bytes d) q.source.g.p q.source.g.x
    (q.source.m d) (q.source.w d) x

structure PriorRdma (y : Direct.Row v d n) (w : Clocks) (r : R)
    (x : Direct.Row v d n) (i : Clocks) : Prop where
  line : Line v d x.r n x.item i
  named : EveningC.Identifies x y.item.point.channel y.item.source r (y.item.ticket-4)
  previous : x.item.ticket+4 = y.item.ticket
  sameSlot : x.item.ticket%4 = y.item.ticket%4
  generation : x.item.ticket/4 + 1 = y.item.ticket/4
  earlier : i.wait < w.pack
  audit : Audited q x
  matched : q.Match x
  returned : ∀ a : Use, EveningC.Returned q.source.g.p q.source.g.x
    ((q.source.m d).writer x (.rdma a.field)) ((q.source.m d).read x (.rdma a.field))
    ((q.source.m d).writer y (.rdma a.field))

structure PriorNvl (y : Direct.Row v d n) (w : Clocks)
    (x : Direct.Row v d n) (i : Clocks) : Prop where
  line : Line v d x.r n x.item i
  owner : EveningC.Owner x y
  previous : x.item.point.index+4 = y.item.point.index
  sameSlot : x.item.point.index%4 = y.item.point.index%4
  generation : x.item.point.index/4 + 1 = y.item.point.index/4
  earlier : i.wait < w.copy ∧ i.finish < w.copy
  audit : Audited q x
  matched : q.Match x
  privateCell : ∀ f : F, EveningC.Returned q.source.g.p q.source.g.x
    ((q.source.w d).fill x f) ((q.source.w d).pull x f) ((q.source.w d).fill y f)
  tile : ∀ b : XWord, EveningC.Returned q.source.g.p q.source.g.x
    ((q.source.m d).writer x (.tile b)) ((q.source.m d).read x (.tile b))
    ((q.source.m d).writer y (.tile b))
  returned : ∀ a : Use, EveningC.Returned q.source.g.p q.source.g.x
    ((q.source.m d).writer x (.slot a)) ((q.source.m d).read x (.slot a))
    ((q.source.m d).writer y (.slot a))

def PreviousRdma (y : Direct.Row v d n) (w : Clocks) (r : R) :=
  ∃ x i, PriorRdma q y w r x i ∧ ∀ z j, PriorRdma q y w r z j → z = x ∧ j = i

def PreviousNvl (y : Direct.Row v d n) (w : Clocks) :=
  ∃ x i, PriorNvl q y w x i ∧ ∀ z j, PriorNvl q y w z j → z = x ∧ j = i

private theorem bitWitness :
    ∀ b : Fin 256, b.val ≠ 0 → ∃ r : R, b.val.testBit r.val = true := by decide +kernel

private theorem previousReader {a : Input} {s : S} {i : Nat} (hi : i < a.total d s) :
    ∃ r, (a.cfg d r).routed s i = true := by
  obtain ⟨t,mem,eq⟩ := a.atTicket hi
  obtain ⟨r,on⟩ := bitWitness (a.mask s d (a.first s + t)) ((a.mem d s t).mp mem).2
  refine ⟨r,?_⟩
  rw [← eq,a.routed r mem]
  exact on

variable (y : Direct.Row v d n) (w : Clocks)

theorem rdmaReader (line : Line v d y.r n y.item w) (r : R) :
    4 ≤ y.item.ticket ∧
      ((B.slice y.item.point.channel).cfg d r).routed y.item.source (y.item.ticket-4) = true ↔
    PreviousRdma q y w r := by
  constructor
  · rintro ⟨large,on⟩
    have lt := y.actual.action.range
    have get := q.exported.2.2.2 d y.item.point.channel y.item.source r (y.item.ticket-4)
    obtain ⟨x,id,audit,only,matchX⟩ := get.mp ⟨by omega,on⟩
    obtain ⟨i,past⟩ := Output.line p.cold x.actual
    have ticket := id.absolute
    have slot : x.item.ticket%4 = y.item.ticket%4 := by omega
    have safe := (q.source.provider d).rdmaReturn (x := x) (y := y) past line
      id.channel id.sender (by omega) slot
    refine ⟨x,i,⟨past,id,by omega,slot,by omega,(safe (.x 7)).1,audit,matchX,
      fun a => (safe a).2.2⟩,?_⟩
    intro z j other
    have eq := only z other.named
    subst z
    exact ⟨rfl,other.line.unique past⟩
  · rintro ⟨x,i,prior,_⟩
    have eq := prior.previous
    exact ⟨by omega,prior.named.copy.hit⟩

theorem rdmaIff (line : Line v d y.r n y.item w) :
    4 ≤ y.item.ticket ↔ ∃ r, PreviousRdma q y w r := by
  constructor
  · intro large
    have lt := y.actual.action.range
    have hi : y.item.ticket-4 < (B.slice y.item.point.channel).total d y.item.source := by omega
    obtain ⟨r,on⟩ := previousReader hi
    exact ⟨r,(rdmaReader q y w line r).mp ⟨large,on⟩⟩
  · rintro ⟨r,prior⟩
    exact ((rdmaReader q y w line r).mpr prior).1

theorem nvlIff (line : Line v d y.r n y.item w) :
    4 ≤ y.item.point.index ↔ PreviousNvl q y w := by
  constructor
  · intro large
    let prev : Point := ⟨y.item.point.channel,y.item.point.index-4⟩
    have used : Consumed v d y.r n prev :=
      Nat.lt_trans (show y.item.point.index-4 < y.item.point.index by omega) y.actual.consumed
    obtain ⟨e,old,point⟩ := Output.origin p.cold used
    let x : Direct.Row v d n := ⟨y.r,e,old⟩
    obtain ⟨i,past⟩ := Output.line p.cold x.actual
    have ch := congrArg Point.channel point
    have pos := congrArg Point.index point
    have owner : EveningC.Owner x y := ⟨ch,rfl⟩
    have index : x.item.point.index = y.item.point.index-4 := pos
    have before : x.item.point.index < y.item.point.index := by omega
    have slot : x.item.point.index%4 = y.item.point.index%4 := by omega
    have data := q.source.provider d
    have privateStep := data.privateReturn past line owner before (.x 7)
    have peerStep := data.peerReturn past line owner before slot (.x 7)
    have audit := data.audit x
    obtain ⟨cells,tile,peer⟩ := audit.reuseOut y owner before
    refine ⟨x,i,⟨past,owner,by omega,slot,by omega,⟨privateStep.1,peerStep.1⟩,audit,
      q.matchRow x,cells,tile,(peer slot).2⟩,?_⟩
    intro z j other
    have same := other.previous
    have eq : z = x := Direct.sameEntry (other.owner.1.trans owner.1.symm)
      (other.owner.2.trans owner.2.symm) (by omega)
    subst z
    exact ⟨rfl,other.line.unique past⟩
  · rintro ⟨x,i,prior,_⟩
    have eq := prior.previous
    omega

structure ReuseAt : Prop where
  line : Line v d y.r n y.item w
  audit : Audited q y
  matched : q.Match y
  credit : 4 ≤ y.item.ticket → ∃ stamp, Funding.Grant v d n y.item w stamp ∧
    ∀ t, Funding.Grant v d n y.item w t → t = stamp
  readers : ∀ r, 4 ≤ y.item.ticket ∧
      ((B.slice y.item.point.channel).cfg d r).routed y.item.source (y.item.ticket-4) = true ↔
    PreviousRdma q y w r
  rdma : 4 ≤ y.item.ticket ↔ ∃ r, PreviousRdma q y w r
  nvl : 4 ≤ y.item.point.index ↔ PreviousNvl q y w

theorem reuseAt (line : Line v d y.r n y.item w) : ReuseAt q y w :=
  ⟨line,(q.source.provider d).audit y,q.matchRow y,Funding.grant (atCut p.cold done) p line,
    rdmaReader q y w line,rdmaIff q y w line,nvlIff q y w line⟩

#assert_proof_axioms rdmaReader
#assert_proof_axioms rdmaIff
#assert_proof_axioms nvlIff
#assert_proof_axioms reuseAt
#print axioms reuseAt
end Q1.Progress.Output.Dispatch.Late.Retry
