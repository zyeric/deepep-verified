import AMJoinFinanced

/-! The dense output of a fixed joined execution.  The inverse query starts
with an arbitrary noninitial write at a mapped output address.  Its key,
merged position, unique visit, grant and the two readbacks are then recovered
without decoding any of these identities from the payload. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program)
open CommVerify.DeepEP.Normal (F Q)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d d' : D} {r : R} {s : S} {t j k : Nat} {f : F}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "joined0" => added z p (Join.guarded u h.cold p m) H

section InputFields
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

/-- Input-level result. The mask is destination-specific and domain names the
source. Only expert indices and weights are localized or filtered. -/
def outputWord (u : DLayout.SharedInput B) (d : D) (r : R) (s : S) (t : Nat) : F → Nat
  | .domain => s.val
  | .mask => (B.mask s d t).val
  | .x w => Nvl.decode (fun i => u.data s t (4*w.val+i.val))
  | .idx a => Nvl.Pack.localize (u.lo d r) (u.experts d r) (u.data s t (1544+a.val))
  | .weight a => Nvl.Pack.filterWeight
      (Nvl.Pack.localize (u.lo d r) (u.experts d r) (u.data s t (1544+a.val)))
      (u.data s t (1548+a.val))

theorem fromInput (u : DLayout.SharedInput B) (d : D) (r : R) (s : S) (t : Nat) (f : F) :
    Q.spec ((u.bytes d).input r) s t f = outputWord u d r s t f := by
  cases f with
  | domain => rfl
  | mask => exact u.mask d s t
  | x w => exact u.field d r s t (.x w) (by intro bad; contradiction)
  | idx a =>
    exact congrArg (Nvl.Pack.localize (u.lo d r) (u.experts d r))
      (u.field d r s t (.idx a) (by intro bad; contradiction))
  | weight a =>
    have localId := congrArg (Nvl.Pack.localize (u.lo d r) (u.experts d r))
      (u.field d r s t (.idx a) (by intro bad; contradiction))
    have filtered := congr (congrArg Nvl.Pack.filterWeight localId)
      (u.field d r s t (.weight a) (by intro bad; contradiction))
    exact filtered

end InputFields

def number (x : Visit v d m) := x.row.item.row B d x.row.r

def originKey (x : Visit v d m) := x.row.item.key B

/-- The entire service clock is fixed even when the queried key is
recovered from the output address alone. -/
theorem sameVisit (x y : Visit v d m) (rank : x.row.r = y.row.r)
    (hit : originKey x = originKey y ∨ number x = number y) : x = y := by
  obtain ⟨⟨r0,e,a⟩,i,l⟩ := x
  obtain ⟨⟨r1,b,c⟩,j0,w⟩ := y
  change r0 = r1 at rank
  subst r1
  have eq : e = b := Or.elim hit (a.byKey c) (a.byRow c)
  subst b
  have ij : i = j0 := l.unique w
  subst j0
  rfl

def joinedMap (z : Supplied u fit h done) (p : Posting v) (d : D) :
    Direct.Map v d m (Carrier z p) z.source.g.A :=
  DHost.liftMap Sum.inl id (z.source.m d)

theorem joinedValues (g : Join.Recorded z p H Y) (d : D) (x : Direct.Row v d m) :
    Direct.Observed Y (joinedMap z p d) (u.bytes d) x := by
  have old := ((z.source.bindings d).prefix x).values
  have rd (a : Direct.Stage) := g.actual.physicalData ((z.source.m d).read x a)
  exact ⟨fun a => (rd a).1.trans (congrArg Sum.inl (old.source a)),
    fun a => (rd (.rdma a)).2.trans (old.rdma a),
    fun a => (rd (.slot a)).2.trans (old.slot a),
    fun a => (rd (.tile a)).2.trans (old.tile a),
    fun a => (rd (.output a)).2.trans (old.output a)⟩

def emitter (z : Supplied u fit h done) (p : Posting v) (x : Visit v d m) (f : F) :
    Carrier z p := .inl ((z.source.m d).writer x.row (.output f))

/-- No visit, logical event, expected key, or value in the query. -/
def Written (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (k : Nat) (d : D) (r : R) (j : Nat) (f : F) (w : Carrier z p) :=
  let P := maskP (added z p (Join.guarded u h.cold p m) H) (Live z p k)
  P.access w = .write ∧ ¬ P.initializes w ∧
    P.address w = (z.source.m d).addr (.output r j f)

theorem emittedBy (fixed0 : OnGraph z) (p : Posting v) (x : Visit v d m) (f : F) (k : Nat) :
    Live z p k (emitter z p x f) ↔ x.clock.finish < k :=
  fixed0.base.endpoint.data.timing.family.exactAt _ _
    (.inl (W2PO.Sparse.Window.allRows z d x.row x.line f).2) k

theorem written_iff (fixed0 : OnGraph z) (H : Checks p → z.source.g.E)
    (k : Nat) (d : D) (r : R) (j : Nat) (f : F) (w : Carrier z p) :
    Written z p H k d r j f w ↔
      ∃ x : Visit v d m, x.row.r = r ∧ number x = j ∧ x.clock.finish < k ∧
        w = emitter z p x f := by
  have binding := z.source.bindings d
  have mem := binding.cells
  constructor
  · rintro ⟨access,regular,addr⟩
    obtain ⟨live,write⟩ := _root_.W2.Mask.wr.mp access
    cases w with
    | inr i =>
      change CommVerify.EventGraph.Access.read = .write at write
      contradiction
    | inl e =>
      rcases mem.writers r j f e write addr with init|⟨y,b,eq⟩
      · exact (regular ⟨live,init⟩).elim
      subst e
      obtain ⟨rank,pos,field⟩ := mem.unique y.r r (y.item.row B d y.r) j b f
        (((binding.prefix y).written b).symm.trans addr)
      subst b
      obtain ⟨clock,path⟩ := Output.line h.cold y.actual
      let x : Visit v d m := ⟨y,clock,path⟩
      exact ⟨x,rank,pos,(emittedBy fixed0 p x f k).mp live,rfl⟩
  rintro ⟨x,rfl,rfl,early,rfl⟩
  exact ⟨_root_.W2.Mask.wr.mpr ⟨(emittedBy fixed0 p x f k).mpr early,mem.emit x.row f⟩,
    fun init => mem.regular x.row f init.2,(binding.prefix x.row).written f⟩

/-- At reached output cells address equality identifies the complete key
even across destinations and fields. No payload injectivity is assumed. -/
theorem alias_iff (fixed0 : OnGraph z) (H : Checks p → z.source.g.E)
    (x : Visit v d m) (y : Visit v d' m) (f b : F) :
    (added z p (Join.guarded u h.cold p m) H).address (emitter z p x f) =
      (added z p (Join.guarded u h.cold p m) H).address (emitter z p y b) ↔
    d = d' ∧ x.row.r = y.row.r ∧ originKey x = originKey y ∧ f = b := by
  constructor
  · intro loc
    have names := fixed0.apart _ _ (x.reached (.output f)) (y.reached (.output b))
      ((x.plane z.source (.output f)).symm.trans (loc.trans (y.plane z.source (.output b))))
    change Channel.Key.output d x.row.r (number x) f =
      Channel.Key.output d' y.row.r (number y) b at names
    obtain ⟨dd,rr,jj,fb⟩ := Channel.Key.output.inj names
    subst d'
    have same := sameVisit x y rr (.inr jj)
    subst y
    exact ⟨rfl,rfl,rfl,fb⟩
  rintro ⟨rfl,rr,keys,rfl⟩
  rw [sameVisit x y rr (.inl keys)]

/-- A read on a restricted execution determines *both* its actual writer
and the loaded value. Masking only changes activity and edges. -/
private theorem exactRead {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {live : Nat → E → Prop} {i out : E} {value : Nat}
    (gate : ∀ k, EveningC.Read (maskP P (live k)) (maskX X (live k)) i out value ↔ m ≤ k)
    (k : Nat) (w : E) (a : Nat) :
    EveningC.Read (maskP P (live k)) (maskX X (live k)) i w a ↔
      m ≤ k ∧ w = out ∧ a = value := by
  have ref := (gate m).mpr (Nat.le_refl _)
  constructor
  · intro hit
    have src : w = out := hit.source.symm.trans ref.source
    have val : a = value := hit.loaded.symm.trans ref.loaded
    subst w a
    exact ⟨(gate k).mp hit,rfl,rfl⟩
  rintro ⟨le,rfl,rfl⟩
  exact (gate k).mpr le

def resultWord (u : DLayout.SharedInput B) (x : Visit v d m) (f : F) :=
  outputWord u d x.row.r (originKey x).1 (originKey x).2 f

theorem cellAt (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (x : Visit v d m) (f : F) (k a : Nat) :
    Night.Cell (Join.witness z p) k d x.row.r (originKey x).1 (originKey x).2 (number x) f a ↔
      x.clock.finish < k ∧ a = resultWord u x f := by
  rw [g.run.table,(fixed0.base.endpoint.data.computed k).1,
    fromInput]
  constructor
  · rintro ⟨⟨item,obs,key,_⟩,value⟩
    have eq := obs.byKey x.row.actual key
    subst item
    exact ⟨(x.endAt.byTime k).mpr obs,value.symm⟩
  rintro ⟨early,eq⟩
  exact ⟨⟨x.row.item,(x.endAt.byTime k).mp early,rfl,rfl⟩,eq.symm⟩

/-- The store and logical snapshot have the visit's finish gate. Physical
fetch and host read have the completion gate, including negative cases
for a wrong writer or an arbitrary wrong payload. -/
structure FieldAt (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) (f : F) : Prop where
  value : (added z p (Join.guarded u h.cold p m) H).writeValue (emitter z p x f) = resultWord u x f
  address : (added z p (Join.guarded u h.cold p m) H).address (emitter z p x f) =
    (z.source.m d).addr (.output x.row.r (number x) f)
  answer : Lookup.answer z.observers d x.row.r (originKey x).1 (originKey x).2 f =
    some (resultWord u x f)
  logical : ∀ k a,
    Night.Cell (Join.witness z p) k d x.row.r (originKey x).1 (originKey x).2 (number x) f a ↔
      x.clock.finish < k ∧ a = resultWord u x f
  physical : ∀ k w, Written z p H k d x.row.r (number x) f w ↔
    x.clock.finish < k ∧ w = emitter z p x f
  readers : DHost.sample (z.observers.host d) x.row f ≠ queueRead z x.row f
  readback : ∀ k w a,
    let P := maskP (added z p (Join.guarded u h.cold p m) H) (Live z p k)
    let W := maskX Y (Live z p k)
    let ok := m ≤ k ∧ w = emitter z p x f ∧ a = resultWord u x f
    (EveningC.Read P W (.inl (DHost.sample (z.observers.host d) x.row f)) w a ↔ ok) ∧
    (EveningC.Read P W (.inl (queueRead z x.row f)) w a ↔ ok)

theorem fieldAt (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (x : Visit v d m) (f : F) :
    FieldAt z p H Y x f := by
  obtain ⟨distinct,gates⟩ := (g.visits d x).outputs f
  have val : x.word u (.output f) = resultWord u x f :=
    fromInput u d x.row.r (originKey x).1 (originKey x).2 f
  have logical := cellAt fixed0 g x f
  have packed := (g.run.terminal m (Nat.le_refl _)).2.2 d x.row.r
    (originKey x).1 (originKey x).2 f
  refine ⟨((gates m).1.mpr (Nat.le_refl _)).stored.trans val,
    ((z.source.bindings d).prefix x.row).written f,
    (packed.2 _).mp ⟨number x,(logical m _).mpr ⟨x.line.ended,rfl⟩⟩,
    logical,?_,distinct,?_⟩
  · intro k w
    rw [written_iff fixed0]
    constructor
    · rintro ⟨y,rank,pos,early,eq⟩
      have same := sameVisit y x rank (.inr pos)
      subst y
      exact ⟨early,eq⟩
    rintro ⟨early,eq⟩
    exact ⟨x,rfl,rfl,early,eq⟩
  intro k w a
  have host := exactRead (P := joined0) (X := Y) (live := Live z p)
    (fun i => (gates i).1) k w a
  have dev := exactRead (P := joined0) (X := Y) (live := Live z p)
    (fun i => (gates i).2) k w a
  rw [← val]
  exact ⟨host,dev⟩

/-- Reader zero indexes the ledger, including on a skip. Its grant is
specialized to the recovered visit's own token, reservation, submission,
landing and mask source, irrespective of the visit's reader. -/
def Wrapped (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) :=
  4 ≤ x.row.item.ticket → ∃ y issue applyAt read request amount,
    H y = H (Join.probe x p) ∧
    Uniform z p H Y y d x.row.item.point.channel x.row.item.source x.row.item.ticket
      x.row.item.token x.clock.send x.clock.pack x.clock.land issue applyAt read request amount

theorem wrapped (g : Join.Recorded z p H Y) (x : Visit v d m) : Wrapped z p H Y x := by
  intro big
  obtain ⟨y,tok,send,land,i,close,report,pack,issue,applyAt,read,request,amount,_,window,pay⟩ :=
    g.grants d x.row.item.point.channel x.row.item.source x.row.item.ticket
      x.row.actual.action.range big
  obtain ⟨arrival,submit,token,src,_⟩ := pay.every x.row.r x ⟨rfl,rfl,rfl,rfl⟩
  have start := (_root_.W2.Open.Landing.unique window.reserved x.reserved).2
  subst tok send land pack
  exact ⟨y,issue,applyAt,read,request,amount,src.trans (g.visits d x).reads.1.symm,pay⟩

/-- The same plan position is used by every field, both original reads,
and the output store projected into the joined carrier. -/
def PlanPosition (z : Supplied u fit h done) (p : Posting v) (x : Visit v d m) :=
  ∃ i release, EvidenceAt z x.row i x.clock release ∧
    Bridge.Matches B d x.row.item (channels u h done fit d).plan x.row.r i ∧
    (∀ j w l, EvidenceAt z x.row j w l → j = i ∧ w = x.clock ∧ l = release) ∧
    ∀ f, queueRead z x.row f = (z.placed.received d).ev i.1 x.row.r (.fetch i.2 f) ∧
      emitter z p x f = .inl ((z.placed.received d).ev i.1 x.row.r (.emit i.2 f))

theorem planPosition (z : Supplied u fit h done) (p : Posting v) (x : Visit v d m) :
    PlanPosition z p x := by
  obtain ⟨i,w,l,ev,only⟩ := entry z x.row
  have eq : w = x.clock := ev.path.batch.line.unique x.line
  subst w
  refine ⟨i,l,ev,ev.mirror.fields.matched,only,?_⟩
  intro f
  obtain ⟨_,dev,out,_⟩ := bothReads z x.row ev f
  exact ⟨dev,congrArg Sum.inl out⟩

structure RowAt (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) : Prop where
  selected : wants B d x.row.r (originKey x).1 (originKey x).2
  unique : ∀ y : Visit v d m, y.row.r = x.row.r →
    (originKey y = originKey x ∨ number y = number x) → y = x
  index : (Output.keys B d x.row.r)[number x]? = some (originKey x)
  ordinal : Output.base B d x.row.r x.row.item.source x.row.item.point.channel +
    Output.tags ((Output.ledger (v.channel x.row.item.point.channel) d x.row.r m).take
      x.row.item.point.index) x.row.item.source = number x
  lanes : ∀ lane, Direct.scatter h.cold Y (joinedMap z p d) lane x.row = some (number x)
  inputs : Direct.Observed Y (joinedMap z p d) (u.bytes d) x.row
  plan : PlanPosition z p x
  life : Life z p H Y x
  credit : Wrapped z p H Y x
  fields : ∀ f, FieldAt z p H Y x f

theorem rowAt (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (x : Visit v d m) :
    RowAt z p H Y x :=
  ⟨x.row.actual.eligible,fun y => sameVisit y x,x.row.actual.source,x.row.actual.ordinal h.cold,
    fun lane => Direct.scatter_ok h.cold (joinedValues g d) lane x.row,
    joinedValues g d x.row,planPosition z p x,g.visits d x,wrapped g x,fieldAt fixed0 g x⟩

theorem requested_iff (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (d : D) (r : R) (s : S) (t : Nat) :
    wants B d r s t ↔ ∃ x : Visit v d m,
      x.row.r = r ∧ originKey x = (s,t) ∧ RowAt z p H Y x := by
  constructor
  · intro want
    obtain ⟨item,a,key,_⟩ := (((Dispatch.atCut h.cold done).rows d r).delivery s t).mp want
    obtain ⟨clock,path⟩ := Output.line h.cold a
    let x : Visit v d m := ⟨⟨r,item,a⟩,clock,path⟩
    exact ⟨x,rfl,key,rowAt fixed0 g x⟩
  rintro ⟨x,rfl,key,proof⟩
  have req := proof.selected
  rw [key] at req
  exact req

theorem dense_iff (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) (d : D) (r : R) (j : Nat) :
    j < (Output.keys B d r).length ↔ ∃ x : Visit v d m,
      x.row.r = r ∧ number x = j ∧ RowAt z p H Y x := by
  constructor
  · intro bound
    obtain ⟨item,a,pos,_⟩ := (((Dispatch.atCut h.cold done).rows d r).rows j).mp bound
    obtain ⟨clock,path⟩ := Output.line h.cold a
    let x : Visit v d m := ⟨⟨r,item,a⟩,clock,path⟩
    exact ⟨x,rfl,pos,rowAt fixed0 g x⟩
  rintro ⟨x,rfl,rfl,_⟩
  exact x.row.actual.address

theorem indexed_iff (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (d : D) (r : R) (s : S) (t j : Nat) :
    (Output.keys B d r)[j]? = some (s,t) ↔ ∃ x : Visit v d m,
      x.row.r = r ∧ originKey x = (s,t) ∧ number x = j ∧ RowAt z p H Y x := by
  constructor
  · intro expected
    obtain ⟨x,rfl,rfl,proof⟩ := (dense_iff fixed0 g d r j).mp
      (List.getElem?_eq_some_iff.mp expected).choose
    exact ⟨x,rfl,Option.some.inj (proof.index.symm.trans expected),rfl,proof⟩
  rintro ⟨x,rfl,key,rfl,proof⟩
  exact proof.index.trans (congrArg some key)

/-- Extensional prefix identity. The expected key is compared with the
physical row index, and the observed word comes from that cut's actual
write. A successful lookup cannot be inferred just from equal data. -/
theorem table_iff (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (k : Nat) (d : D) (r : R) (s : S) (t j : Nat) (f : F) (a : Nat) :
    Night.Cell (Join.witness z p) k d r s t j f a ↔
      (Output.keys B d r)[j]? = some (s,t) ∧
      ∃ w, Written z p H k d r j f w ∧ (joined0).writeValue w = a := by
  constructor
  · intro hit
    have seen := hit
    rw [g.run.table] at seen
    have key := ((fixed0.base.endpoint.data.computed k).2.1 d r s t j f a seen).2.2.1
    obtain ⟨x,rfl,origin,rfl,proof⟩ := (indexed_iff fixed0 g d r s t j).mp key
    have obs := proof.fields f
    have logical := obs.logical k a
    rw [origin] at logical
    obtain ⟨early,val⟩ := logical.mp hit
    exact ⟨key,emitter z p x f,(obs.physical k _).mpr ⟨early,rfl⟩,obs.value.trans val.symm⟩
  rintro ⟨key,w,wr,val⟩
  obtain ⟨x,rfl,origin,rfl,proof⟩ := (indexed_iff fixed0 g d r s t j).mp key
  have obs := proof.fields f
  obtain ⟨early,eq⟩ := (obs.physical k w).mp wr
  subst w
  have hit := (obs.logical k a).mpr ⟨early,val.symm.trans obs.value⟩
  rw [origin] at hit
  exact hit

structure Rows (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) : Prop where
  every : ∀ d, ∀ x : Visit v d m, RowAt z p H Y x
  requested : ∀ d r s t, wants B d r s t ↔ ∃ x : Visit v d m,
    x.row.r = r ∧ originKey x = (s,t) ∧ RowAt z p H Y x
  dense : ∀ d r j, j < (Output.keys B d r).length ↔ ∃ x : Visit v d m,
    x.row.r = r ∧ number x = j ∧ RowAt z p H Y x
  indexed : ∀ d r s t j, (Output.keys B d r)[j]? = some (s,t) ↔ ∃ x : Visit v d m,
    x.row.r = r ∧ originKey x = (s,t) ∧ number x = j ∧ RowAt z p H Y x
  recover : ∀ k d r j f w, Written z p H k d r j f w ↔ ∃ x : Visit v d m,
    x.row.r = r ∧ number x = j ∧ x.clock.finish < k ∧ w = emitter z p x f ∧ RowAt z p H Y x
  snapshots : ∀ k d r s t j f a, Night.Cell (Join.witness z p) k d r s t j f a ↔
    (Output.keys B d r)[j]? = some (s,t) ∧
    ∃ w, Written z p H k d r j f w ∧ (added z p (Join.guarded u h.cold p m) H).writeValue w = a
  aliasing : ∀ d d', ∀ x : Visit v d m, ∀ y : Visit v d' m, ∀ f b,
    (added z p (Join.guarded u h.cold p m) H).address (emitter z p x f) =
      (added z p (Join.guarded u h.cold p m) H).address (emitter z p y b) ↔
    d = d' ∧ x.row.r = y.row.r ∧ originKey x = originKey y ∧ f = b

theorem rows (fixed0 : OnGraph z) (g : Join.Recorded z p H Y) : Rows z p H Y := by
  refine ⟨fun _ => rowAt fixed0 g,requested_iff fixed0 g,dense_iff fixed0 g,
    indexed_iff fixed0 g,?_,table_iff fixed0 g,fun _ _ => alias_iff fixed0 H⟩
  intro k d r j f w
  rw [written_iff fixed0]
  constructor
  · rintro ⟨x,rank,pos,early,eq⟩
    exact ⟨x,rank,pos,early,eq,rowAt fixed0 g x⟩
  rintro ⟨x,rank,pos,early,eq,_⟩
  exact ⟨x,rank,pos,early,eq⟩

/-- Two different actual stores contain the same word at the completion
cut. Both readers of the first entry reject the second store as source. -/
def ExchangeRejected (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x y : Visit v d m) (f : F) (a : Nat) :=
  let P := maskP (added z p (Join.guarded u h.cold p m) H) (Live z p m)
  let W := maskX Y (Live z p m)
  let i : Carrier z p := .inl (DHost.sample (z.observers.host d) x.row f)
  let j : Carrier z p := .inl (queueRead z x.row f)
  let l := emitter z p x f
  let r := emitter z p y f
  originKey x ≠ originKey y ∧ number x ≠ number y ∧ P.address l ≠ P.address r ∧
    Written z p H m d x.row.r (number x) f l ∧ Written z p H m d y.row.r (number y) f r ∧
    P.writeValue l = a ∧ P.writeValue r = a ∧
    EveningC.Read P W i l a ∧ EveningC.Read P W j l a ∧
    ¬ EveningC.Read P W i r a ∧ ¬ EveningC.Read P W j r a

theorem exchangeRejected (all : Rows z p H Y) (x y : Visit v d m)
    (rank : x.row.r = y.row.r) (different : originKey x ≠ originKey y) (f : F) (a : Nat)
    (left : resultWord u x f = a) (right : resultWord u y f = a) :
    ExchangeRejected z p H Y x y f a := by
  have pos : number x ≠ number y := by
    intro eq
    exact different (congrArg originKey (sameVisit x y rank (.inr eq)))
  have apart : (joined0).address (emitter z p x f) ≠ (joined0).address (emitter z p y f) :=
    fun eq => different (((all.aliasing d d x y f f).mp eq).2.2.1)
  have diff : emitter z p y f ≠ emitter z p x f :=
    fun eq => apart (congrArg (joined0).address eq.symm)
  have l := (all.every d x).fields f
  have r := (all.every d y).fields f
  have yes := l.readback m (emitter z p x f) a
  have no := l.readback m (emitter z p y f) a
  exact ⟨different,pos,apart,(l.physical m _).mpr ⟨x.line.ended,rfl⟩,
    (r.physical m _).mpr ⟨y.line.ended,rfl⟩,l.value.trans left,r.value.trans right,
    yes.1.mpr ⟨Nat.le_refl _,rfl,left.symm⟩,yes.2.mpr ⟨Nat.le_refl _,rfl,left.symm⟩,
    fun hit => diff (no.1.mp hit).2.1,fun hit => diff (no.2.mp hit).2.1⟩

open Independent (good fits)
local notation "p0" => Posting.now good

theorem equalDataClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      ∃ H Y, Join.Recorded z p0 H Y ∧ Rows z p0 H Y ∧
        ∃ a b, Repetition z p0 H Y a b ∧ ExchangeRejected z p0 H Y a b .domain 0 := by
  obtain ⟨m,h0,first,strong,_,_,H0,Y0,g,a,b,again,_⟩ := recordedClient
  have all := rows strong.fixed g
  have rank := again.first.reader.trans again.second.reader.symm
  have diff : originKey a ≠ originKey b := by
    intro eq
    have same := sameVisit a b rank (.inl eq)
    exact Nat.lt_irrefl _ (show a.row.item.point.index < a.row.item.point.index by
      have lt := again.lt
      rwa [← same] at lt)
  exact ⟨m,h0,first,H0,Y0,g,all,a,b,again,
    exchangeRejected all a b rank diff .domain 0
      (congrArg Fin.val again.first.sender) (congrArg Fin.val again.second.sender)⟩

#assert_proof_axioms fromInput
#assert_proof_axioms sameVisit
#assert_proof_axioms joinedValues
#assert_proof_axioms emittedBy
#assert_proof_axioms written_iff
#assert_proof_axioms alias_iff
#assert_proof_axioms exactRead
#assert_proof_axioms cellAt
#assert_proof_axioms fieldAt
#assert_proof_axioms wrapped
#assert_proof_axioms planPosition
#assert_proof_axioms rowAt
#assert_proof_axioms requested_iff
#assert_proof_axioms dense_iff
#assert_proof_axioms indexed_iff
#assert_proof_axioms table_iff
#assert_proof_axioms rows
#assert_proof_axioms exchangeRejected
#assert_proof_axioms equalDataClient
#print axioms rows
#print axioms equalDataClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
