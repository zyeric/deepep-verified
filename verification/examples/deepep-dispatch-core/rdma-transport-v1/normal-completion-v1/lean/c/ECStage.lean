import O1CellValue
import O1Handoff
import ECReuse
import CommVerify.Completion

/-! The private forwarder buffer is different from the receiver tile.
A logical copy number is local to one destination/channel/reader. Physical
ids and all control events are supplied before the read-source proof. -/
namespace EveningC
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Direct
open CommVerify.DeepEP.Normal (F Q)
open CommVerify.EventGraph CommVerify.Completion

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat} {E A : Type}

structure Group where
  destination : D
  channel : D
  reader : R
  issuer : Nat
  issue : Nat
  tick : Nat

def group (x : Row v d n) : Group :=
  ⟨d,x.item.point.channel,x.r,0,x.item.point.index,x.item.clock⟩

theorem group_inj {x y : Row v d n} (h : group x = group y) : x = y :=
  sameEntry (congrArg Group.channel h) (congrArg Group.reader h) (congrArg Group.issue h)

/-- These fields are event identities. The whole word at a given offset
in one issuer's private buffer is overwritten on each new merged visit. -/
structure Gear (v : Pair.Trace B) (d : D) (n : Nat) (E A : Type) where
  addr : D → R → F → A
  fill : Row v d n → F → E
  pull : Row v d n → F → E
  ready : Row v d n → E
  fire : Row v d n → E
  drain : Row v d n → E
  publish : Row v d n → E
  consume : Row v d n → E
  finish : Row v d n → E
  tag : E → Option Group
  job : Row v d n → GroupCopy

variable {P : Program E A Nat} {X : Execution E Nat} {m : Direct.Map v d n E A}
  {w : Gear v d n E A} {x y : Row v d n} {i j : Clocks}

def At (x : Row v d n) (i : Clocks) := Line v d x.r n x.item i

def Owner (x y : Row v d n) := x.item.point.channel = y.item.point.channel ∧ x.r = y.r

def Gear.place (w : Gear v d n E A) (x : Row v d n) (f : F) :=
  w.addr x.item.point.channel x.r f

/-- Full coverage for this private buffer. Other writers, e.g. in-flight
copies outside the consumed rows, may be retained with a separation proof.
The separation is only required where no typed writer label was provided. -/
structure Buffer (P : Program E A Nat) (X : Execution E Nat) (w : Gear v d n E A) : Prop where
  load : ∀ x f, P.access (w.pull x f) = .read
  store : ∀ x f, P.access (w.fill x f) = .write
  regular : ∀ x f, ¬ P.initializes (w.fill x f)
  fromTile : ∀ x f, P.address (w.pull x f) = w.place x f
  toTile : ∀ x f, P.address (w.fill x f) = w.place x f
  cover : ∀ x f z, P.access z = .write → P.address z = w.place x f →
    P.initializes z ∨ (∃ y, Owner x y ∧ z = w.fill y f) ∨
      X.coherence z (w.fill x f) ∨ X.cause (w.pull x f) z

/-- A source-only observation supplies local computation and matched links.
It need not include a destination write, publication, or receiver visibility.
The group descriptor is structural. No payload is obtained from its effect tag. -/
structure Capture (P : Program E A Nat) (X : Execution E Nat)
    (m : Direct.Map v d n E A) (w : Gear v d n E A) : Prop where
  cold : v.state 0 = Pair.initial B
  ok : Consistent P X
  buffer : Buffer P X w
  visit : ∀ x, w.tag (w.fire x) = some (group x) ∧ w.tag (w.drain x) = some (group x) ∧
    (w.job x).copy.ordinal = x.item.point.index ∧ (w.job x).copy.bytes = 1584
  tagged : ∀ x f, w.tag (w.fill x f) = some (group x) ∧ w.tag (w.pull x f) = some (group x)
  waited : ∀ x, (w.job x).covers 0 .read = true
  write : ∀ x f, P.writeValue (w.fill x f) = X.readValue (m.read x (.rdma f))
  inbound : ∀ x f, Link P X (m.read x (.rdma f)) (w.fill x f)
  arrived : ∀ x f, Link P X (w.fill x f) (w.ready x)
  issued : ∀ x, Link P X (w.ready x) (w.fire x)
  reads : ∀ x f, Link P X (w.fire x) (w.pull x f)
  returns : ∀ x f, (w.job x).covers 0 .read = true → Link P X (w.pull x f) (w.drain x)
  again : ∀ x y i j, At x i → At y j → Owner x y → i.wait < j.copy →
    ∀ f, Link P X (w.drain x) (w.fill y f)

namespace Capture
variable (h : Capture P X m w)
include h

theorem supply (x : Row v d n) (f) : Link P X (w.fill x f) (w.pull x f) :=
  .trans (h.arrived x f) (.trans (h.issued x) (h.reads x f))

theorem released (x : Row v d n) (f) : Link P X (m.read x (.rdma f)) (w.drain x) :=
  .trans (h.inbound x f) (.trans (h.supply x f) (h.returns x f (h.waited x)))

theorem reuse (same : Owner x y) (lt : x.item.point.index < y.item.point.index) (f) :
    X.cause (w.pull x f) (w.fill y f) := by
  obtain ⟨i,a⟩ := line h.cold x.actual
  obtain ⟨j,b⟩ := line h.cold y.actual
  have before := Reuse.stagingLine a b same.1 same.2 lt
  exact (Link.trans (h.returns x f (h.waited x)) (h.again x y i j a b same before f)).cause h.ok

theorem source (x : Row v d n) (f) : X.readsFrom (w.pull x f) = w.fill x f := by
  have mem := h.buffer
  apply h.ok.readsFromUnique (mem.load x f) ((h.supply x f).cause h.ok)
  intro z wr loc
  have addr := loc.trans (mem.fromTile x f)
  have alias := addr.trans (mem.toTile x f).symm
  rcases mem.cover x f z wr addr with init | ⟨y,same,rfl⟩ | rest
  · exact .inr (.inl (h.ok.initializationCoherent wr (mem.store x f) alias init (mem.regular x f)))
  · rcases Nat.lt_trichotomy y.item.point.index x.item.point.index with old | eq | later
    · exact .inr (.inl (h.ok.causalWritesCoherent wr (mem.store x f) alias
        (h.ok.causeTrans ((h.supply y f).cause h.ok) (h.reuse ⟨same.1.symm,same.2.symm⟩ old f))))
    · exact .inl (congrArg (fun r => w.fill r f) (sameEntry same.1 same.2 eq.symm).symm)
    · exact .inr (.inr (h.reuse same later f))
  · exact .inr rest

theorem copied (x : Row v d n) (f) :
    X.readValue (w.pull x f) = X.readValue (m.read x (.rdma f)) := by
  rw [h.ok.valueAgreement (h.buffer.load x f),h.source,h.write]

theorem exactVisit (x y : Row v d n) (f) :
    X.readsFrom (w.pull x f) = w.fill y f ↔ x = y := by
  rw [h.source]
  refine ⟨fun same => group_inj (Option.some.inj ?_),by rintro rfl; rfl⟩
  rw [← (h.tagged x f).1,same,(h.tagged y f).1]

theorem issuer (x : Row v d n) : (w.job x).copy.owner = 0 ∧ (w.job x).committed = true := by
  have done := h.waited x
  simp only [GroupCopy.covers,Bool.and_eq_true,beq_iff_eq] at done
  exact done.1

end Capture

#assert_proof_axioms group_inj
#assert_proof_axioms Capture.reuse
#assert_proof_axioms Capture.source
#assert_proof_axioms Capture.exactVisit
#assert_proof_axioms Capture.copied
#assert_proof_axioms Capture.issuer
#print axioms Capture.source
end EveningC
