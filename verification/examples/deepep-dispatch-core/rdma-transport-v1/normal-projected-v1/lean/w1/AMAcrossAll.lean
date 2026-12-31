import AMAcrossLand

/-! A boundary for quantifying over extra causes in the original X.
Allow any class capable of ordering either way in the sense of picking
at least one of the two directions for each distinct pair. A single
landed packet then suffices for a failing execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F XWord)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {R : Event p → Event p → Prop}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
    {U : Execution (Event p) Nat → Prop}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "model0" => W2.Rise.model u fit h done
local notation "prog" => ordered (program old) R

def SendsAll (z : Supplied u fit h done) (cold : v.state 0 = Pair.initial B)
    (k : Nat) (q : Posting w) (X : Execution (Event p) Nat) :=
  let L := byCut (_root_.W2.Stream.trace u.bytes cold p) k
  let D := W2.Full.prefixAt z k
  ∀ i j e f, InBoth z cold k q i e → InBoth z cold k q j f →
    (maskX X L).cause i j → (maskX z.source.g.x D).cause e f

def CanOrder (p : Posting v) (U : Execution (Event p) Nat → Prop) :=
  ∀ i j : Event p, i ≠ j → ∃ X, U X ∧ (X.cause i j ∨ X.cause j i)

theorem canOrderFull (g : Builds u cold p R) (safe : Acyclic R) :
    CanOrder p (Consistent prog) := by
  intro i j ne
  by_cases back : Chain R j i
  · have ok := tight (_root_.W2.Stream.spans u.bytes cold p) (FieldOrder.covers u cold p g) safe
    exact ⟨_,ok,.inr (back.causal ok)⟩
  obtain ⟨X,ok,edge⟩ := (Channel.possibleEdge_iff u cold g safe i j).mpr ⟨ne,back⟩
  exact ⟨X,ok,.inl edge⟩

theorem GraphLift.obstruction (lift : GraphLift model0 n cold X Y) (le : k ≤ n)
    (can : CanOrder p U) (seen : ReachedAt w m k Clocks.land) :
    ∃ Z, U Z ∧ ¬ SendsAll model0 cold k q Z := by
  obtain ⟨d,x,lt⟩ := seen
  have ne : F.x 7 ≠ F.x 8 := fun eq => (by decide : (7 : XWord) ≠ 8) (F.x.inj eq)
  obtain ⟨i,j,l,r,diff,absent,back⟩ := lift.landingPair le x lt (.x 7) (.x 8) ne
  obtain ⟨Z,yes,edge⟩ := can i j diff
  refine ⟨Z,yes,?_⟩
  intro sends
  rcases edge with fwd|rev
  · exact absent (sends _ _ _ _ l r ⟨l.1.inside,r.1.inside,fwd⟩).2.2
  exact back (sends _ _ _ _ r l ⟨r.1.inside,l.1.inside,rev⟩).2.2

theorem GraphLift.universal (lift : GraphLift model0 n cold X Y) (le : k ≤ n)
    (can : CanOrder p U) :
    ((∀ Z, U Z → SendsAll model0 cold k q Z) ↔ ¬ ReachedAt w m k Clocks.land) ∧
    ((∀ Z, U Z → SendsAll model0 cold k q Z) ↔
      ¬ ∃ i : Event p, ∃ e, InBoth model0 cold k q i e) := by
  have phase := (lift.original.phases lift.fixed le).2.1
  suffices eq : (∀ Z, U Z → SendsAll model0 cold k q Z) ↔ ¬ ReachedAt w m k Clocks.land from
    ⟨eq,eq.trans (not_congr phase.symm)⟩
  constructor
  · intro all seen
    obtain ⟨Z,yes,bad⟩ := lift.obstruction le can seen
    exact bad (all Z yes)
  intro none _ _ i _ e _ l _ _
  exact (none (phase.mp ⟨i,e,l⟩)).elim

theorem GraphTransfers.all_iff (t : GraphTransfers model0 n cold p q)
    (le : k ≤ n) (g : Builds u cold p R) (safe : Acyclic R) :
    ((∀ X, Consistent prog X → SendsAll model0 cold k q X) ↔ ¬ ReachedAt w m k Clocks.land) ∧
    ((∀ X, Consistent prog X → SendsAll model0 cold k q X) ↔
      ¬ ∃ i : Event p, ∃ e, InBoth model0 cold k q i e) := by
  obtain ⟨_,_,lift⟩ := t.seed
  exact lift.universal le (canOrderFull g safe)

theorem GraphTransfers.failure_iff (t : GraphTransfers model0 n cold p q)
    (le : k ≤ n) (g : Builds u cold p R) (safe : Acyclic R) :
    ReachedAt w m k Clocks.land ↔
      ∃ X, Consistent prog X ∧ ¬ SendsAll model0 cold k q X ∧
        ∃ Y : Execution (Event q) Nat, GraphLift model0 n cold X Y ∧
          (FamilyAt u cold R X → FamilyAt u h.cold (steps u h.cold q) Y) := by
  constructor
  · intro seen
    obtain ⟨_,_,lift⟩ := t.seed
    obtain ⟨Z,ok,bad⟩ := lift.obstruction le (canOrderFull g safe) seen
    obtain ⟨_,_,pair⟩ := t.full R Z g ok
    exact ⟨Z,ok,bad,pair⟩
  rintro ⟨Z,ok,bad,_⟩
  exact Classical.byContradiction fun none => bad (((t.all_iff le g safe).1.mpr none) Z ok)

#assert_proof_axioms canOrderFull
#assert_proof_axioms GraphLift.obstruction
#assert_proof_axioms GraphLift.universal
#assert_proof_axioms GraphTransfers.all_iff
#assert_proof_axioms GraphTransfers.failure_iff
#print axioms GraphTransfers.all_iff
#print axioms GraphTransfers.failure_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
