import ECPath
import ECFieldsObserved
import ECFieldsFrame
import ECFieldsPack

/-! A client of the actual Provider, including field-specific operand
causality, signed output, exact mapped write set and the optional source
operand interface. The source obligations are independent of the ordinary
landing-to-output contract. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace EveningC.Fields
open CommVerify.DeepEP.Normal (F Use Q K)
open CommVerify.EventGraph
open Q1.Progress Q1.Progress.Output
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open Nvl.Pack (signed spec)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Direct.Bytes B d} {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
  {m : Direct.Map v d n E A} {w : Gear v d n E A}

/-- Alternate entry for a provider whose landing operation has already
been lowered to the actual source reads. No pack-value premise here. -/
theorem withInputs (flight : Capture P X m w) (memory : Direct.Memory flight.cold P X m)
    (links : Handoffs P X m w) {addr : S → Nat → Nat → A} {read : Direct.Row v d n → Nat → E}
    (inputs : ∀ x f, Cells P a x f addr (read x))
    (encode : ∀ x f, P.writeValue (m.writer x (.rdma f)) =
      assembled x.item.source (fun i => X.readValue (read x i)) f)
    (transmit : ∀ x f, P.writeValue (peer m x f) = X.readValue (w.pull x f))
    (stage : ∀ x b, P.writeValue (m.writer x (.tile b)) = X.readValue (m.read x (.slot (.x b))))
    (emit : ∀ x f, P.writeValue (m.writer x (.output f)) = Q.compute (a.input x.r)
      (fun u => X.readValue (m.read x (.slot u))) (fun b => X.readValue (m.read x (.tile b))) f) :
    Provider v n a P X m w :=
  ⟨flight,memory,links,⟨packedStores flight.ok inputs encode,transmit,stage,emit⟩⟩

variable (h : Provider v n a P X m w)
include h

theorem inputSeparated {x : Direct.Row v d n} {f : F} {addr : S → Nat → Nat → A}
    {load : Nat → E} (inputs : Cells P a x f addr load) {i : Nat} (need : sourceCell f i)
    (y : Direct.Row v d n) :
    P.initializes (X.readsFrom (load i)) ∧ X.readValue (load i) = source a x i ∧
    (∀ t, P.address (m.writer y t) ≠ inputAt addr x i) ∧
    ∀ g, P.address (w.fill y g) ≠ inputAt addr x i := by
  have seen := inputs.sourceRead h.flight.ok i need
  have layout := h.memory.layout h.flight.ok h.ordered h.operations
  exact ⟨seen.1,seen.2.2,
    fun t => inputs.separate i need ((layout t).writer y) ((layout t).regular y),
    fun g => inputs.separate i need (h.flight.buffer.store y g) (h.flight.buffer.regular y g)⟩

theorem mappedWriter (x : Direct.Row v d n) (f : F) (z : E) :
    regularAt P z (m.addr (.output x.r (x.item.row B d x.r) f)) ↔
      X.readsFrom (m.read x (.output f)) = z := by
  rw [onlyEmitter h.memory h.flight.ok h.ordered h.operations,(h.fetch x f).1]
  exact eq_comm

theorem mappedRows (r : R) (k : Nat) (f : F) :
    (∃ z, regularAt P z (m.addr (.output r k f))) ↔
      ∃ e, Actual v d r n e ∧ e.row B d r = k :=
  footprint h.memory h.flight.ok h.ordered h.operations r k f

theorem mappedRowsDone (done : Done v n) (r : R) (k : Nat) (f : F) :
    (∃ z, regularAt P z (m.addr (.output r k f))) ↔ k < (keys B d r).length :=
  completeFootprint h.memory h.flight.ok h.ordered h.operations done r k f

private theorem scalarPath (x : Direct.Row v d n) (f : F) (u : Use) (use : slotInput f u) :
    X.cause (m.writer x (.rdma u.field)) (m.read x (.output f)) := by
  have p := h.passage x u
  have ok := h.flight.ok
  have prior := ok.causeTrans p.landing.earlier (ok.causeTrans p.inbound p.buffer.earlier)
  have slot := ok.causeTrans p.outbound p.target.earlier
  have tail := ok.causeTrans ((h.links.scalar x f u use).cause ok) (h.answer x f).earlier
  exact ok.causeTrans prior (ok.causeTrans slot tail)

/-- The operand read-to-emit edges are real control edges. In particular,
weight computation depends on two incoming words on this same execution. -/
theorem dependency (x : Direct.Row v d n) (f g : F) (need : needs f g) :
    X.cause (m.writer x (.rdma g)) (m.read x (.output f)) := by
  rcases need with eq | ⟨k,rfl,rfl⟩
  · subst g
    cases f with
    | x b => exact (h.hidden x b).ordered
    | domain => exact scalarPath h x .domain (.domain 0) rfl
    | mask => exact scalarPath h x .mask (.mask 0) rfl
    | idx k => exact scalarPath h x (.idx k) (.idx k) rfl
    | weight k => exact scalarPath h x (.weight k) (.weight k) (.inr rfl)
  · exact scalarPath h x (.weight k) (.idx k) (.inl rfl)

theorem weightAt (x : Direct.Row v d n) (k : K)
    (fit : a.lo x.r + a.experts x.r < 2147483648) :
    X.cause (m.writer x (.rdma (.idx k))) (m.read x (.output (.weight k))) ∧
    X.cause (m.writer x (.rdma (.weight k))) (m.read x (.output (.weight k))) ∧
    (signed (X.readValue (m.read x (.output (.idx k)))),
      X.readValue (m.read x (.output (.weight k)))) =
      spec (a.lo x.r) (a.experts x.r) (signed (source a x (1544+k.val)))
        (source a x (1548+k.val)) :=
  ⟨dependency h x _ _ (.inr ⟨k,rfl,rfl⟩),dependency h x _ _ (.inl rfl),
    (topOutput (h.binding.prefix x).values k fit).2.2⟩

#assert_proof_axioms withInputs
#assert_proof_axioms inputSeparated
#assert_proof_axioms mappedWriter
#assert_proof_axioms mappedRows
#assert_proof_axioms mappedRowsDone
#assert_proof_axioms dependency
#assert_proof_axioms weightAt
#print axioms inputSeparated
#print axioms weightAt
end EveningC.Fields
