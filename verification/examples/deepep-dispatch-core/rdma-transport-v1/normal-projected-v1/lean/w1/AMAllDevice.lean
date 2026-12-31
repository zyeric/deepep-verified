import AMCollect

/-! Universal transport of actual causes to one fixed device graph.
The event map may cover only part of the graph. Quantification over
all consistent executions forces totality on just this image. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Event Posting Issue)
open EveningC.SerialCut (program execution)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {R : Event p → Event p → Prop} {C : (Issue v → Nat) → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "prog" => ordered (program sch) R

def AllDevice (z : Supplied u fit h done) (p : Posting v) (R : Event p → Event p → Prop) :=
  ∀ X, Consistent (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R) X →
    ∀ i j e f, Image p z.source i e → Image p z.source j f →
      X.cause i j → z.source.g.x.cause e f

def BlocksMissing (z : Supplied u fit h done) (p : Posting v) (R : Event p → Event p → Prop) :=
  ∀ i j e f, Image p z.source i e → Image p z.source j f →
    i ≠ j → ¬ z.source.g.x.cause e f → Chain R j i

def MarkedTotal (s : Source v n u) :=
  ∀ e f, Marked s e → Marked s f → e ≠ f → s.g.x.cause e f ∨ s.g.x.cause f e

/-- For the specified pair, absence of a reverse path is the precise
condition for a possible extra cause. Inserting it preserves RF,
read values and coherence from the least consistent execution. -/
theorem possibleEdge_iff (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    {p : Posting v} {R : Event p → Event p → Prop}
    (g : Builds u cold p R) (safe : Acyclic R) (i j : Event p) :
    (∃ X, Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X ∧
      X.cause i j) ↔ i ≠ j ∧ ¬ Chain R j i := by
  constructor
  · rintro ⟨X,ok,edge⟩
    exact ⟨fun eq => ok.causeIrrefl i (eq.symm ▸ edge),
      fun back => ok.causeIrrefl i (ok.causeTrans edge (back.causal ok))⟩
  rintro ⟨ne,free⟩
  obtain ⟨ok,edge⟩ := invertFree (_root_.W2.Stream.spans u.bytes cold p)
    (FieldOrder.covers u cold p g) safe (Ne.symm ne) free
  exact ⟨_,ok,edge⟩

theorem allDevice_iff (g : Builds u h.cold p R) (safe : Acyclic R) :
    AllDevice z p R ↔ BlocksMissing z p R := by
  constructor
  · intro all i j e f a b ne absent
    apply Classical.byContradiction
    intro free
    obtain ⟨X,ok,edge⟩ := (possibleEdge_iff u h.cold g safe i j).mpr ⟨ne,free⟩
    exact absent (all X ok i j e f a b edge)
  intro blocks X ok i j e f a b edge
  apply Classical.byContradiction
  intro absent
  have possible := (possibleEdge_iff u h.cold g safe i j).mp ⟨X,ok,edge⟩
  exact possible.2 (blocks i j e f a b possible.1 absent)

theorem allDeviceDelivered_iff (fixed0 : OnGraph z) (sent : Delivers z p C R) :
    AllDevice z p R ↔ BlocksMissing z p R :=
  allDevice_iff ((delivers_iff p C fixed0).mp sent).1 ((exactOrder p C fixed0).mp sent).1

/-- Missing both orientations forces a cycle in the logical order. -/
theorem totalNeeded (fixed0 : OnGraph z) (g : Builds u h.cold p R) (safe : Acyclic R)
    (all : AllDevice z p R) : MarkedTotal z.source := by
  intro e f left right ne
  obtain ⟨i,a⟩ := ((fixed0.images p).range e).mpr left
  obtain ⟨j,b⟩ := ((fixed0.images p).range f).mpr right
  have diff : i ≠ j := fun eq => ne (((fixed0.images p).exactPair i e j f a b).mp eq)
  have blocks := (allDevice_iff g safe).mp all
  by_cases yes : z.source.g.x.cause e f
  · exact .inl yes
  apply Or.inr
  apply Classical.byContradiction
  intro no
  exact safe i (.join (blocks j i f e b a (Ne.symm diff) no) (blocks i j e f a b diff yes))

theorem incomparableBlocks (fixed0 : OnGraph z) (p : Posting v) (C : (Issue v → Nat) → Prop)
    {e f : z.source.g.E} (left : Marked z.source e) (right : Marked z.source f)
    (ne : e ≠ f) (forward : ¬ z.source.g.x.cause e f) (backward : ¬ z.source.g.x.cause f e) :
    ¬ ∃ T, Delivers z p C T ∧ AllDevice z p T := by
  rintro ⟨T,sent,all⟩
  have g := ((delivers_iff p C fixed0).mp sent).1
  have safe := ((exactOrder p C fixed0).mp sent).1
  exact (totalNeeded fixed0 g safe all e f left right ne).elim forward backward

/-- In fact the generated order must agree with the physical order
on this entire domain. This is stronger than transporting a chosen X. -/
theorem exactDeviceChain (fixed0 : OnGraph z) (g : Builds u h.cold p R) (safe : Acyclic R)
    (all : AllDevice z p R) {i j : Event p} {e f : z.source.g.E}
    (a : Image p z.source i e) (b : Image p z.source j f) :
    Chain R i j ↔ z.source.g.x.cause e f := by
  constructor
  · intro path
    have ok := tight (_root_.W2.Stream.spans u.bytes h.cold p) (FieldOrder.covers u h.cold p g) safe
    exact all _ ok i j e f a b path
  intro edge
  have ne : j ≠ i := by
    intro eq
    have same := ((fixed0.images p).exactPair j f i e b a).mp eq
    exact z.source.g.ok.causeIrrefl e (same ▸ edge)
  exact (allDevice_iff g safe).mp all j i f e b a ne
    (fun rev => z.source.g.ok.causeIrrefl e (z.source.g.ok.causeTrans edge rev))

theorem exactDeviceCause (fixed0 : OnGraph z) (g : Builds u h.cold p R)
    (all : AllDevice z p R) {X : Execution (Event p) Nat} (ok : Consistent prog X)
    {i j : Event p} {e f : z.source.g.E} (a : Image p z.source i e) (b : Image p z.source j f) :
    X.cause i j ↔ z.source.g.x.cause e f :=
  ⟨all X ok i j e f a b,fun edge => ((exactDeviceChain fixed0 g (chain_free ok) all a b).mpr edge).causal ok⟩

#assert_proof_axioms possibleEdge_iff
#assert_proof_axioms allDevice_iff
#assert_proof_axioms allDeviceDelivered_iff
#assert_proof_axioms totalNeeded
#assert_proof_axioms incomparableBlocks
#assert_proof_axioms exactDeviceChain
#assert_proof_axioms exactDeviceCause
#print axioms allDevice_iff
#print axioms totalNeeded
#print axioms exactDeviceCause
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
