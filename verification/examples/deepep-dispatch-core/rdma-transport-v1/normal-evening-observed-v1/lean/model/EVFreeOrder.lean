import EVFreeData

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC (Read readOf)
open EveningC.SerialCut (prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 720000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t k : Nat}


variable {i j : Event p} {r0 w w' : Carrier z p} {Z : Execution (Carrier z p) Nat}
local notation "rule" => Join.guarded u h.cold p m
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "PG" => added z p rule H
local notation "PC" => _root_.W2.Mask.program PG (Live z p k)
local notation "YC" => _root_.W2.Mask.execution Y (Live z p k)
local notation "base" => EveningC.SerialCut.program sch

/-- On a conflicting pair of live images the logical order is exactly
the cause in every consistent alternative cut. Idle coordinates of a
masked execution need not have the reference cause. -/
theorem freeConflict (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (left : Match z p i w) (right : Match z p j w')
    (here : Live z p k w) (there : Live z p k w') (pair : conflict base i j) :
    Z.cause w w' ↔ prior sch i j := by
  refine ⟨?_,fun t => Definite.conflictCause g ok left right pair t there⟩
  intro edge
  have ne : i ≠ j := fun eq => ok.causeIrrefl w'
    (((Join.identity fixed0 left right).mp eq) ▸ edge)
  have sp := _root_.W2.Stream.spans u.bytes h.cold p
  have split : prior sch i j ∨ localOrder base j i := by
    rcases pair with ⟨same,(⟨wi,rj|wj⟩|⟨ri,wj⟩)⟩
    · exact (writeReadOrder sp wi rj same).elim Or.inl
        (fun t => .inr ⟨t,same.symm,.inr ⟨rj,wi⟩⟩)
    · exact (sp.ordered i j wi wj same ne).elim Or.inl
        (fun t => .inr ⟨t,same.symm,.inl ⟨wj,.inr wi⟩⟩)
    exact (writeReadOrder sp wj ri same.symm).elim
      (fun t => .inr ⟨t,same.symm,.inl ⟨wj,.inl ri⟩⟩) Or.inl
  rcases split with good | bad
  · exact good
  exact (ok.causeIrrefl _ (ok.causeTrans edge
    (Definite.conflictCause g ok right left bad.2 bad.1 here))).elim

theorem coClock (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (left : Match z p i w) (right : Match z p j w') :
    Z.coherence w w' ↔ (PC).access w = .write ∧ (PC).access w' = .write ∧
      (PC).address w = (PC).address w' ∧ prior sch i j := by
  constructor
  · intro co
    obtain ⟨a,b,addr⟩ := ok.coherenceTyped co
    refine ⟨a,b,addr,?_⟩
    have ne : i ≠ j := by
      intro eq
      have same := (Join.identity fixed0 left right).mp eq
      subst w'
      exact ok.coherenceIrrefl _ co
    obtain ⟨live,wr⟩ := _root_.W2.Mask.wr.mp a
    have wa := (label rule H left).trans wr
    have wb := (label rule H right).trans (_root_.W2.Mask.wr.mp b).2
    have site := (sameAddress g.binds g.run left right).mpr addr
    rcases (_root_.W2.Stream.spans u.bytes h.cold p).ordered i j wa wb site ne with lt | gt
    · exact lt
    have rev := Definite.conflictCause g ok right left
      ⟨site.symm,.inl ⟨wb,.inr wa⟩⟩ gt live
    exact (ok.coherenceIrrefl _ (ok.coherenceTrans co
      (ok.causalWritesCoherent b a addr.symm rev))).elim
  rintro ⟨a,b,addr,lt⟩
  have wa := (label rule H left).trans (_root_.W2.Mask.wr.mp a).2
  obtain ⟨live,wr⟩ := _root_.W2.Mask.wr.mp b
  have site := (sameAddress g.binds g.run left right).mpr addr
  exact ok.causalWritesCoherent a b addr (Definite.conflictCause g ok left right
    ⟨site,.inl ⟨wa,.inr ((label rule H right).trans wr)⟩⟩ lt live)

theorem freeCo (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (left : Match z p i w) (right : Match z p j w') :
    Z.coherence w w' ↔ (YC).coherence w w' :=
  (coClock fixed0 g ok left right).trans
    (coClock fixed0 g (k := k) (g.actual.restriction k) left right).symm

#assert_proof_axioms freeConflict
#assert_proof_axioms coClock
#assert_proof_axioms freeCo
#print axioms freeCo
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
