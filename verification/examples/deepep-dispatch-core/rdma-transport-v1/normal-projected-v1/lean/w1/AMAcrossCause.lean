import AMAcrossChain

/-! Compose the active match with the fixed image of the continuation.
The graph, posting pair and two executions are chosen once. Actual
conflicting causes agree. Across addresses only field chains are sent. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Q1.Progress.Evening (Provider)
open Entrance
open Cross (Match)
set_option maxRecDepth 65536
set_option maxHeartbeats 21500000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event p} {e f : z.source.g.E}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q

def Projects (z : Supplied u fit h done) (cold : v.state 0 = Pair.initial B)
    (n : Nat) (q : Posting w) (i : Event p) (e : z.source.g.E) :=
  ∃ j : Event q, Match u cold h.cold n i j ∧ Channel.Image q z.source j e

theorem Projects.inside (a : Projects z cold n q i e) : byCut old n i := by
  obtain ⟨_,pair,_⟩ := a
  exact pair.left

theorem Projects.access (a : Projects z cold n q i e) :
    (program old).access i = z.source.g.p.access e := by
  obtain ⟨_,pair,view⟩ := a
  exact pair.access.trans (Channel.typed h.cold view).1

theorem Projects.injective (a : Projects z cold n q i e) (b : Projects z cold n q j f)
    (fixed0 : OnGraph z) : i = j ↔ e = f := by
  obtain ⟨_,l,x⟩ := a
  obtain ⟨_,r,y⟩ := b
  rw [← (fixed0.images q).exactPair _ _ _ _ x y]
  exact ⟨by rintro rfl; exact l.only r,by rintro rfl; exact l.swap.only r.swap⟩

theorem Lift.graph (pair : Lift z n cold X Y) (fixed0 : OnGraph z) :
    Running z q (steps u h.cold q) Y :=
  running fixed0 (FieldOrder.self u h.cold q) pair.run.valid

structure PairFacts (z : Supplied u fit h done) (cold : v.state 0 = Pair.initial B)
    (X : Execution (Event p) Nat) (i j : Event p) (e f : z.source.g.E) : Prop where
  identity : i = j ↔ e = f
  location : (program (_root_.W2.Stream.trace u.bytes cold p)).address i = (program (_root_.W2.Stream.trace u.bytes cold p)).address j ↔
    z.source.g.p.address e = z.source.g.p.address f
  overlap : conflict (program (_root_.W2.Stream.trace u.bytes cold p)) i j ↔ conflict z.source.g.p e f
  coherence : X.coherence i j ↔ z.source.g.x.coherence e f
  cause : conflict (program (_root_.W2.Stream.trace u.bytes cold p)) i j → (X.cause i j ↔ z.source.g.x.cause e f)
  required : Chain (steps u cold p) i j → X.cause i j ∧ z.source.g.x.cause e f

theorem Lift.pairFacts (pair : Lift z n cold X Y) (fixed0 : OnGraph z)
    (a : Projects z cold n q i e) (b : Projects z cold n q j f) :
    PairFacts z cold X i j e f := by
  have same := a.injective b fixed0
  have ea := a.access
  have eb := b.access
  obtain ⟨i',l,x⟩ := a
  obtain ⟨j',r,y⟩ := b
  obtain ⟨addr,co,ca⟩ := (pair.graph fixed0).conflicts _ _ _ _ x y
  have rel := pair.original.relations _ _ _ _ l r
  have loc : (program old).address i = (program old).address j ↔
      z.source.g.p.address e = z.source.g.p.address f := (l.alias r).trans addr
  have matchConflict : conflict (program old) i j ↔ conflict (program new) i' j' := by
    simp only [conflict,program,l.location,r.location,l.access,r.access]
  refine ⟨same,loc,?_,rel.2.2.1.trans co,fun bad =>
    rel.2.1.trans (ca (matchConflict.mp bad)),?_⟩
  · unfold conflict
    rw [loc,ea,eb]
  intro path
  have liftedPath := (chainAcross pair.original l r).mp path
  exact ⟨rel.2.1.mpr (liftedPath.causal pair.run.valid),
    Channel.chainDevice done (fixed0.images q) fixed0.apart x y liftedPath⟩

/-- At a common logical cut, the receiver alone gates a required
device cause. The predecessor is brought in by past closure. -/
theorem PairFacts.window (facts : PairFacts z cold X i j e f) (main : Endpoint z)
    (l : byCut old k i) (r : byCut old k j) :
    let live := W2.Full.prefixAt z k
    let D := maskX z.source.g.x live
    let A := maskX X (byCut old k)
    (D.coherence e f ↔ live e ∧ live f ∧ A.coherence i j) ∧
    (conflict (program old) i j → (D.cause e f ↔ live f ∧ A.cause i j)) ∧
    (Forced p (maskP (ordered (program old) (steps u cold p)) (byCut old k)) i j →
      A.cause i j ∧ (D.cause e f ↔ live f)) := by
  have past := main.data.timing.family.past k e f
  refine ⟨⟨fun co => ⟨co.1,co.2.1,l,r,facts.coherence.mpr co.2.2⟩,
    fun co => ⟨co.1,co.2.1,facts.coherence.mp co.2.2.2.2⟩⟩,?_,?_⟩
  · intro bad
    refine ⟨fun cause => ⟨cause.2.1,l,r,(facts.cause bad).mpr cause.2.2⟩,?_⟩
    rintro ⟨here,_,_,cause⟩
    have sent := (facts.cause bad).mp cause
    exact ⟨past sent here,here,sent⟩
  intro forced
  obtain ⟨src,tgt⟩ := facts.required ((cutCause u cold p r).mp forced)
  exact ⟨⟨l,r,src⟩,fun edge => edge.2.1,fun here => ⟨past tgt here,here,tgt⟩⟩

#assert_proof_axioms Projects.inside
#assert_proof_axioms Projects.access
#assert_proof_axioms Projects.injective
#assert_proof_axioms Lift.graph
#assert_proof_axioms Lift.pairFacts
#assert_proof_axioms PairFacts.window
#print axioms Lift.pairFacts
#print axioms PairFacts.window
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
