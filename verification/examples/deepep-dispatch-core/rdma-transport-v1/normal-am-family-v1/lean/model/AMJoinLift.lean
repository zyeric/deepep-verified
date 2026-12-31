import AMJoinSteps
import AMJoinObserve

/-! Gluing an original execution without changing any of its
active causes is possible exactly on overlap agreement. A separate
criterion characterizes a lift with causal prefix closure. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {Y : Execution (Carrier z p) Nat}

structure Whole (z : Supplied u fit h done) (p : Posting v)
    (R : Event p → Event p → Prop) (X : Execution (Event p) Nat)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) : Prop where
  valid : Consistent (added z p R F) Y
  logical : ∀ i j a b, Match z p i a → Match z p j b → (X.cause i j ↔ Y.cause a b)
  physical : ∀ e f, Y.cause (.inl e) (.inl f) ↔ z.source.g.x.cause e f
  physicalCo : ∀ e f, Y.coherence (.inl e) (.inl f) ↔ z.source.g.x.coherence e f
  physicalData : ∀ e, Y.readsFrom (.inl e) = .inl (z.source.g.x.readsFrom e) ∧
    Y.readValue (.inl e) = z.source.g.x.readValue e
  data : ∀ i a, Match z p i a → (_root_.W2.Stream.trace u.bytes h.cold p).access i = .read →
    X.readValue i = Y.readValue a ∧ Match z p (X.readsFrom i) (Y.readsFrom a)
  co : ∀ i j a b, Match z p i a → Match z p j b → (X.coherence i j ↔ Y.coherence a b)
  restriction : ∀ k, Consistent (maskP (added z p R F) (Live z p k)) (maskX Y (Live z p k))

theorem Whole.required (joint : Whole z p R X F Y) : Realizes z p z.source.g.x.cause X :=
  fun i j e f l r =>
    (joint.logical i j (.inl e) (.inl f) l r).trans (joint.physical e f)

theorem whole (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (agree : Realizes z p z.source.g.x.cause X) :
    Whole z p R X F Z :=
  ⟨together fixed0 binds run agree,fun _ _ _ _ => sameCause fixed0 F run agree,
    fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ => ⟨rfl,rfl⟩,
    fun _ _ => reads binds run,fun _ _ _ _ => sameCo F run,cuts fixed0 binds run agree⟩

theorem lift_iff (fixed0 : OnGraph z) (binds : Bound z p F) (run : Running z p R X) :
    (∃ Y, Whole z p R X F Y) ↔ Realizes z p z.source.g.x.cause X :=
  ⟨fun ⟨_,ok⟩ => ok.required,fun agree => ⟨_,whole fixed0 binds run agree⟩⟩

def Closed (z : Supplied u fit h done) (p : Posting v) (X : Execution (Event p) Nat) :=
  ∀ k i j, active (_root_.W2.Stream.trace u.bytes h.cold p) i →
    X.cause i j → Seen z p k j → Seen z p k i

theorem closed_iff (fixed0 : OnGraph z) (binds : Bound z p F) (run : Running z p R X) :
    (∃ Y, Whole z p R X F Y ∧ ∀ k, Past Y (Live z p k)) ↔
      Realizes z p z.source.g.x.cause X ∧ Closed z p X := by
  constructor
  · rintro ⟨Y,good,all⟩
    refine ⟨good.required,?_⟩
    rintro k i j used edge ⟨b,right,on0⟩
    obtain ⟨a,left⟩ := (domain fixed0 i).mpr used
    exact ⟨a,left,all k a b ((good.logical i j a b left right).mp edge) on0⟩
  rintro ⟨agree,law⟩
  exact ⟨_,whole fixed0 binds run agree,fun k => (past_iff fixed0 F run agree).mpr (law k)⟩

#assert_proof_axioms Whole.required
#assert_proof_axioms whole
#assert_proof_axioms lift_iff
#assert_proof_axioms closed_iff
#print axioms closed_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
