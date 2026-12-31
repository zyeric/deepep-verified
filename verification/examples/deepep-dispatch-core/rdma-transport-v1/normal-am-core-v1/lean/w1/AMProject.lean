import AMCycle
import AMFieldBuild
import AMHeld

/-! Pairwise access projection. Even across destinations or different
stages, address, writer, read-from and coherence are decided by the same
logical key and generation. Only at a shared address do we compare cause.
All claims transport to any actual, valid paired restrictions retaining
the two reads. The two cuts need not even be on the same clock. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Program Execution Consistent)
open EveningC (Read)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Posting Event)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {r w t z : E} {a b i j : Nat} {same : Prop} {live : E → Prop}

structure Located (P : Program E A Nat) (X : Execution E Nat)
    (r w t z : E) (a b i j : Nat) (same : Prop) : Prop where
  first : Read P X r w a
  second : Read P X t z b
  slot : P.address w = P.address z ↔ same
  paired : same → Generations P X r w t z i j

namespace Located
variable (l : Located P X r w t z a b i j same)
include l

theorem alias : (P.address r = P.address t ↔ same) ∧
    (P.address r = P.address z ↔ same) ∧ (P.address w = P.address t ↔ same) := by
  rw [← l.first.same,← l.second.same]
  exact ⟨l.slot,l.slot,l.slot⟩

theorem writer : w = z ↔ same ∧ i = j := by
  refine ⟨fun eq => ?_,fun h => (l.paired h.1).writer.mpr h.2⟩
  have hit := l.slot.mp (congrArg P.address eq)
  exact ⟨hit,(l.paired hit).writer.mp eq⟩

theorem source : X.readsFrom r = z ↔ same ∧ i = j := by
  rw [l.first.source,l.writer]

theorem co (ok : Consistent P X) : X.coherence w z ↔ same ∧ i < j := by
  refine ⟨fun edge => ?_,fun h => (l.paired h.1).co.mpr h.2⟩
  have hit := l.slot.mp (ok.coherenceTyped edge).2.2
  exact ⟨hit,(l.paired hit).co.mp edge⟩

theorem restrict (ok : Consistent (maskP P live) (maskX X live)) (x : live r) (y : live t) :
    Located (maskP P live) (maskX X live) r w t z a b i j same := by
  have left := retain ok l.first x
  have right := retain ok l.second y
  exact ⟨left,right,l.slot,fun hit => (l.paired hit).cut x (_root_.W2.Mask.wr.mp left.write).1
    y (_root_.W2.Mask.wr.mp right.write).1⟩
end Located
end

namespace Port
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {s : Source v n u}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    (a b : Port v n)
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "orig" => ordered (program base) R

def Compare (cold : v.state 0 = Pair.initial B) (s : Source v n u)
    (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) :=
  Located (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X (a.rd p) (a.wr p) (b.rd p) (b.wr p) (a.word u) (b.word u)
    a.gen b.gen (a.name = b.name) ∧
  Located s.g.p s.g.x (a.read s) (a.write s) (b.read s) (b.write s) (a.word u) (b.word u)
    a.gen b.gen (a.name = b.name)

theorem project (run : LocalRun u cold R X) (cover : Covers (program base) X.cause)
    (sep : Separates s) : Compare a b cold s R X := by
  have l := (a.logical run).1
  have r := (b.logical run).1
  have q := (a.physical s).1
  have t := (b.physical s).1
  have loc := a.address b run sep
  refine ⟨⟨l,r,loc.1,?_⟩,⟨q,t,loc.2,?_⟩⟩
  · intro eq
    have left := advances p u cold s a b eq
    have right := advances p u cold s b a eq.symm
    have addr := loc.1.mpr eq
    exact generations run.valid l r addr (fun same => (left.1 same).1)
      (fun lt => cover _ _ ⟨(left.2 lt).1,l.same.symm.trans addr,.inr ⟨l.read,r.write⟩⟩)
      (fun gt => cover _ _ ⟨(right.2 gt).1,r.same.symm.trans addr.symm,.inr ⟨r.read,l.write⟩⟩)
  intro eq
  have left := advances p u cold s a b eq
  have right := advances p u cold s b a eq.symm
  exact generations s.g.ok q t (loc.2.mpr eq) (fun same => (left.1 same).2)
    (fun lt => (left.2 lt).2) (fun gt => (right.2 gt).2)

theorem fieldProject (g : FieldOrder.Builds u cold p R) (ok : Consistent orig X)
    (sep : Separates s) : Compare a b cold s R X :=
  project a b (FieldOrder.fromBuilds u cold p g ok).1
    (fun i j e => (FieldOrder.covers u cold p g i j e).causal ok) sep

theorem pairedCuts (c : Compare a b cold s R X) {left : Event p → Prop} {right : s.g.E → Prop}
    (ok : Consistent (maskP orig left) (maskX X left))
    (valid : Consistent (maskP s.g.p right) (maskX s.g.x right))
    (l : left (a.rd p)) (l' : left (b.rd p)) (r : right (a.read s)) (r' : right (b.read s)) :
    Located (maskP orig left) (maskX X left) (a.rd p) (a.wr p) (b.rd p) (b.wr p)
      (a.word u) (b.word u) a.gen b.gen (a.name = b.name) ∧
    Located (maskP s.g.p right) (maskX s.g.x right)
      (a.read s) (a.write s) (b.read s) (b.write s)
      (a.word u) (b.word u) a.gen b.gen (a.name = b.name) := by
  exact ⟨c.1.restrict ok l l',c.2.restrict valid r r'⟩

#assert_proof_axioms Located.alias
#assert_proof_axioms Located.writer
#assert_proof_axioms Located.source
#assert_proof_axioms Located.co
#assert_proof_axioms Located.restrict
#assert_proof_axioms project
#assert_proof_axioms fieldProject
#assert_proof_axioms pairedCuts
#print axioms fieldProject
#print axioms pairedCuts
end Port
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
