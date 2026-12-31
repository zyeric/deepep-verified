import ECPath
import ECReusePending
import ECReuseWords

/-! A prefix need not admit a Binding. We allow arbitrary pre-cut landing
accesses (including metadata-only visits) and issued, unconsumed peer
writes. The receiver's own tile may keep separated extra stores. Only
the dense output still requires a census by actual output row. -/
namespace EveningC.Partial
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (F Use XWord Q)
open Reuse (Sites LandingLayout Handover LandingWords PeerWrites)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A} {z : Sites E}

structure Mapped (P : Program E A Nat) (m : Direct.Map v d n E A) (t : Stage) : Prop where
  reader : ∀ x, P.access (m.read x t) = .read
  writer : ∀ x, P.access (m.writer x t) = .write
  regular : ∀ x, ¬ P.initializes (m.writer x t)
  load : ∀ x, P.address (m.read x t) = m.addr (cell x t)
  store : ∀ x, P.address (m.writer x t) = m.addr (cell x t)

structure Dense (cold : v.state 0 = Pair.initial B) (P : Program E A Nat)
    (X : Execution E Nat) (m : Direct.Map v d n E A) : Prop where
  fetch : ∀ x f, P.access (m.read x (.output f)) = .read
  destination : ∀ x f, P.address (m.read x (.output f)) = m.addr (cell x (.output f))
  emit : ∀ x f, P.access (m.writer x (.output f)) = .write
  regular : ∀ x f, ¬ P.initializes (m.writer x (.output f))
  stores : ∀ x f, ∃ l k, scatter cold X m l x = some k ∧
    P.address (m.writer x (.output f)) = m.addr (.output x.r k f)
  unique : ∀ r s j k f g, m.addr (.output r j f) = m.addr (.output s k g) →
    r = s ∧ j = k ∧ f = g
  writers : ∀ r k f y, P.access y = .write → P.address y = m.addr (.output r k f) →
    P.initializes y ∨ ∃ x g, y = m.writer x (.output g)

structure Prefix (v : Pair.Trace B) (n : Nat) (a : Bytes B d) (P : Program E A Nat)
    (X : Execution E Nat) (m : Direct.Map v d n E A) (w : Gear v d n E A) (z : Sites E) : Prop where
  flight : Capture P X m w
  links : Handoffs P X m w
  landing : LandingLayout P m z
  credit : Handover P X m z
  data : LandingWords P m a
  lookup : ∀ x f, z.load x.item.point.channel x.item.source x.r x.item.ticket .copy
    x.item.clock f = m.read x (.rdma f)
  slots : ∀ u, Mapped P m (.slot u)
  grants : PeerWrites P X m w ∨ (∀ u, Plane P m (.slot u))
  tiles : ∀ b, Mapped P m (.tile b)
  census : ∀ x b y, P.access y = .write → P.address y = P.address (m.read x (.tile b)) →
    P.initializes y ∨ (∃ u, cell u (.tile b) = cell x (.tile b) ∧ y = m.writer u (.tile b)) ∨
    Reuse.Side X m x (.tile b) y
  dense : Dense flight.cold P X m
  transmit : ∀ x f, P.writeValue (peer m x f) = X.readValue (w.pull x f)
  stage : ∀ x b, P.writeValue (m.writer x (.tile b)) = X.readValue (m.read x (.slot (.x b)))
  emit : ∀ x f, P.writeValue (m.writer x (.output f)) = Q.compute (a.input x.r)
    (fun u => X.readValue (m.read x (.slot u))) (fun b => X.readValue (m.read x (.tile b))) f

namespace Prefix
variable (h : Prefix v n a P X m w z)
include h

theorem ordered : Ordered X m := (h.flight.edges h.links).ordered h.flight.cold h.flight.ok

theorem incoming (x : Row v d n) (f : F) :
    Read P X (m.read x (.rdma f)) (m.writer x (.rdma f)) (a.wire x f) := by
  obtain ⟨i,l⟩ := line h.flight.cold x.actual
  have ticks := l.ordered
  have tick := l.action
  have inside : x.item.clock < n := by omega
  have act : Reuse.Access (v.channel x.item.point.channel) d x.item.source x.r
      x.item.ticket .copy x.item.clock := .copy x.actual.action.event
  have typed := h.landing.typed _ _ _ _ _ _ act inside f (.inl rfl)
  have value := h.credit.word (f := f) h.landing h.flight.cold h.flight.ok h.data act inside (.inl rfl) l.token
  rw [h.lookup x f] at value
  have rd := typed.1
  rw [h.lookup x f] at rd
  exact readOf h.flight.ok rd (h.ordered.supply x _)
    (h.credit.consumed h.landing h.flight.cold h.flight.ok x f (h.lookup x f)) value

theorem passage (x : Row v d n) (u : Use) : Passage a P X m w x u := by
  have ok := h.flight.ok
  have rd := h.incoming x u.field
  have mid := readOf ok (h.flight.buffer.load x u.field) ((h.flight.supply x u.field).cause ok)
    (h.flight.source x u.field) ((h.flight.copied x u.field).trans rd.loaded)
  have t := h.slots u
  have src : X.readsFrom (m.read x (.slot u)) = m.writer x (.slot u) := by
    rcases h.grants with g | complete
    · exact Reuse.sideCurrent (m := m) (x := x) (t := .slot u) ok (t.reader x)
        (t.writer x) (t.regular x) ((t.load x).trans (t.store x).symm)
        (h.ordered.supply x (.slot u)) (g.cover h.flight.cold ok h.ordered x u)
    · exact (complete u).current ok h.ordered x
  have val : X.readValue (m.read x (.slot u)) = a.wire x u.field := by
    rw [ok.valueAgreement (t.reader x),src]
    exact (h.transmit x u.field).trans mid.loaded
  exact ⟨rd,mid,readOf ok (t.reader x) (h.ordered.supply x (.slot u)) src val,
    (h.flight.inbound x _).cause ok,(h.links.deposit x _).cause ok,
    ⟨(congrArg w.tag mid.source).trans (h.flight.tagged x _).1,(h.flight.visit x).2.2.1⟩,
    fun k => ⟨Fields.wireByte rd.loaded k,Fields.wireByte mid.loaded k,Fields.wireByte val k⟩⟩

theorem localTile (x : Row v d n) (b : XWord) :
    Read P X (m.read x (.tile b)) (m.writer x (.tile b)) (a.wire x (.x b)) := by
  have ok := h.flight.ok
  have t := h.tiles b
  have before := h.ordered.supply x (.tile b)
  have src : X.readsFrom (m.read x (.tile b)) = m.writer x (.tile b) := by
    apply Reuse.sideCurrent (x := x) (t := .tile b) (m := m) ok (t.reader x) (t.writer x)
      (t.regular x) ((t.load x).trans (t.store x).symm) before
    intro y wr loc
    rcases h.census x b y wr loc with init | ⟨u,alias,rfl⟩ | sep
    · exact .inl init
    · exact .inr (Reuse.classified ok h.ordered alias)
    · exact .inr sep
  apply readOf ok (t.reader x) before src
  rw [ok.valueAgreement (t.reader x),src,h.stage]
  exact (h.passage x (.x b)).target.loaded

theorem index (l : ReceiverLane) (x : Row v d n) :
    scatter h.flight.cold X m l x = some (x.item.row B d x.r) := by
  apply position
  intro y
  exact (h.passage y (.domain l)).target.loaded.trans
    (CommVerify.DeepEP.Normal.Chain.Packed.domain _ _ _)

theorem actualStore (x : Row v d n) (f : F) :
    P.address (m.writer x (.output f)) = m.addr (.output x.r (x.item.row B d x.r) f) := by
  obtain ⟨l,k,pos,loc⟩ := h.dense.stores x f
  rw [h.index l x] at pos
  cases Option.some.inj pos
  exact loc

theorem output (x : Row v d n) (f : F) :
    Read P X (m.read x (.output f)) (m.writer x (.output f)) (a.value x f) := by
  have ok := h.flight.ok
  have before := h.ordered.supply x (.output f)
  have rd := h.dense.fetch x f
  have src : X.readsFrom (m.read x (.output f)) = m.writer x (.output f) := by
    apply ok.readsFromUnique rd before
    intro y wr same
    have loc := same.trans (h.dense.destination x f)
    rcases h.dense.writers _ _ _ y wr loc with init | ⟨u,g,rfl⟩
    · exact .inr (.inl (ok.initializationCoherent wr (h.dense.emit x f)
        (loc.trans (h.actualStore x f).symm) init (h.dense.regular x f)))
    have eq := (h.actualStore u g).symm.trans loc
    obtain ⟨r,k,rfl⟩ := h.dense.unique _ _ _ _ _ _ eq
    have id : u = x := rowUnique (x := u) (y := x) g (by
      simp only [cell,Cell.output.injEq]; exact ⟨r,k,trivial⟩)
    subst u
    exact .inl rfl
  apply readOf ok rd before src
  rw [ok.valueAgreement rd,src,h.emit,funext (fun u => (h.passage x u).target.loaded),
    funext (fun b => (h.localTile x b).loaded)]
  exact congrFun (a.compute x) f

theorem delivered (x : Row v d n) : Delivered h.flight.cold a P X m x := by
  obtain ⟨i,l⟩ := line h.flight.cold x.actual
  refine ⟨⟨i,l,fun _ r => r.unique l⟩,
    ⟨?_,fun f => (h.incoming x f).loaded,fun u => (h.passage x u).target.loaded,
     fun b => (h.localTile x b).loaded,fun f => (h.output x f).loaded⟩,
    fun j => h.index j x,h.actualStore x,(Inverse.pull_iff h.flight.cold (fun _ => rfl)).mpr
      ⟨x.actual,rfl⟩⟩
  intro t
  cases t with
  | rdma f => exact (h.incoming x f).source
  | slot u => exact (h.passage x u).target.source
  | tile b => exact (h.localTile x b).source
  | output f => exact (h.output x f).source

end Prefix
#assert_proof_axioms Prefix.passage
#assert_proof_axioms Prefix.localTile
#assert_proof_axioms Prefix.delivered
#print axioms Prefix.delivered
end EveningC.Partial
