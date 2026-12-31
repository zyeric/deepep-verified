import AMFieldFragment

/-! Matched events have equal labels. A simple label test selects
exactly the field-dependent part of Depends. Reuse the old pairing
for records, reads and coherence, and the actual stitch for cause. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Label Posting Event byCut)
open Cross (Match SamePrefix Keeps stitch)
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i i' : Event p} {j j' : Event q}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
    {same : Viability.PairedSame v w n}
local notation "nameOf" => _root_.W2.Stream.label

def selected : Label → Label → Prop
  | .inr (.inr (.inr (.inl (.inr (_,b))))), .inr (.inr (.inr (.inr (.inl (_,f))))) => f = .x b
  | .inr (.inr (.inl (.inr (_,t)))), .inr (.inr (.inr (.inr (.inl (_,f))))) =>
      EveningC.Fields.slotInput f t
  | _,_ => True

theorem edge_iff : Edge p i i' ↔ Depends p i i' ∧ selected (nameOf p i) (nameOf p i') := by
  constructor
  · intro edge
    refine ⟨parent p edge,?_⟩
    cases edge with
    | arg => exact rfl
    | scalar _ _ _ hit => exact hit
    | _ => exact True.intro
  rintro ⟨dep,test⟩
  cases dep with
  | input x f => exact .input x f
  | post x f => exact .post x f
  | save e b => exact .save e b
  | arg e b f =>
    have hit : f = .x b := test
    subst f
    exact .arg e b
  | operand e t f => exact .scalar e t f test

theorem edgeAcross (data : SamePrefix u cold init n X Y)
    (a : Match u cold init n i j) (b : Match u cold init n i' j') :
    Edge p i i' ↔ Edge q j j' := by
  rw [edge_iff,edge_iff,a.name,b.name,(data.relations _ _ _ _ a b).1]

theorem observed (s : Fragment u cold n X) (kept : Keeps same p q)
    (init : w.state 0 = Pair.initial B) :
    SamePrefix u cold init n X (stitch u cold init n q X) := by
  have aux := Cross.samePrefix s.auxiliary kept init
  refine ⟨aux.records,aux.forward,aux.backward,aux.reads,?_⟩
  intro i j i' j' a b
  have rel := aux.relations i j i' j' a b
  have cause := a.cause b X
  have co : X.coherence i i' ↔ (stitch u cold init n q X).coherence j j' := rel.2.2.1
  exact ⟨rel.1,cause,co,fun k =>
    ⟨and_congr (a.stamp k) (and_congr (b.stamp k) cause),
      and_congr (a.stamp k) (and_congr (b.stamp k) co)⟩⟩

#assert_proof_axioms edge_iff
#assert_proof_axioms edgeAcross
#assert_proof_axioms observed
#print axioms observed
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
