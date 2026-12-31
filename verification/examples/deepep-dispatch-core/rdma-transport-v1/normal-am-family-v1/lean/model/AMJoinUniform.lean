import AMJoinAcross

/-! One execution on q serves all carriers, all original admissible
orders and all consistent X. Only the explicit witness reflects the
whole causal relation. All originals preserve the demanded observations. -/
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

variable {q : Posting v} {m r : Event q} {e f : Carrier z q}
    {H : Checks q → z.source.g.E} {Y : Execution (Carrier z q) Nat}
local notation "later0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "strong" => guarded u h.cold q n
local notation "nowX" => witness z q
local notation "nowP" => added z q strong H
local notation "shows" => Represents z q

variable (fixed0 : OnGraph z) (binds : Bound z q H)
    (chosen : Running z q (guarded u h.cold q n) (witness z q))
    (joint : Whole z q (guarded u h.cold q n) (witness z q) H Y)

include chosen joint in
theorem uniformRead (run : Running z p R X) (a : shows i e) (rd : (sch).access i = .read) :
    X.readValue i = Y.readValue e ∧ Represents z q (X.readsFrom i) (Y.readsFrom e) := by
  obtain ⟨m,l,hit⟩ := a
  have read : (later0).access m = .read := (l.access u h.cold done).symm.trans rd
  have old := run.exactRun.full.reads i rd
  have new := chosen.exactRun.full.reads m read
  have src := l.source u h.cold done
  obtain ⟨num,b⟩ := joint.data m e hit read
  refine ⟨old.loaded.trans ((src.payload u h.cold done).trans (new.loaded.symm.trans num)),
    _,?_,b⟩
  rw [old.source,new.source]
  exact src

include fixed0 binds chosen in
theorem uniformAddress (l : shows i e) (w : shows j f) :
    (sch).addr i = (sch).addr j ↔ (nowP).address e = (nowP).address f := by
  have _ := fixed0
  obtain ⟨m,a,left⟩ := l
  obtain ⟨r,b,right⟩ := w
  rw [a.location u h.cold done,b.location u h.cold done]
  exact sameAddress binds chosen left right

include chosen joint in
theorem uniformPair (g : Builds u h.cold p R) (run : Running z p R X)
    (l : shows i e) (w : shows j f) :
    (X.coherence i j ↔ Y.coherence e f) ∧
    (conflict (EveningC.SerialCut.program sch) i j → (X.cause i j ↔ Y.cause e f)) ∧
    ((witness z p).cause i j ↔ Y.cause e f) ∧
    (Chain (steps u h.cold p) i j → X.cause i j ∧ Y.cause e f) ∧
    (guarded u h.cold p n i j → (nowP).programOrder e f) := by
  obtain ⟨m,a,left⟩ := l
  obtain ⟨r,b,right⟩ := w
  have agrees := joint.logical m r e f left right
  have old := run.exactRun.full
  have new := chosen.exactRun.full
  refine ⟨?_,?_,(witnessMove a b z).trans agrees,?_,?_⟩
  · have same := a.coherence b u h.cold done
    rw [← old.coherence,← new.coherence] at same
    exact same.trans (joint.co m r e f left right)
  · intro clash
    have moved := (a.conflict b u h.cold done).mp clash
    exact (run.exactRun.directions i j clash).trans
      ((a.samePrior b u h.cold done clash.1).trans
        ((chosen.exactRun.directions m r moved).symm.trans agrees))
  · intro path
    have moved := (a.chain b h.cold done (R := steps u h.cold p)
      (T := steps u h.cold q) (fun _ _ _ _ c d => c.steps d u h.cold done)).mp path
    have lemma0 {A : Type} {S T U : A → A → Prop} {i j : A} (edge : Chain S i j)
        (gen : ∀ i j, S i j → Chain T i j) (base : ∀ i j, T i j → U i j)
        (trans : ∀ {i j k}, U i j → U j k → U i k) : U i j := by
      induction edge with
      | edge key =>
        have chain := gen _ _ key
        clear key
        induction chain with
        | edge y => exact base _ _ y
        | join _ _ l r => exact trans l r
      | join _ _ l r => exact trans l r
    exact ⟨lemma0 path g (fun _ _ => old.valid.programOrderCausal) old.valid.causeTrans,
      agrees.mp (lemma0 moved (buildsGuarded (h := h))
        (fun _ _ => new.valid.programOrderCausal) new.valid.causeTrans)⟩
  exact fun dep => Or.inr ⟨m,r,left,right,(guardMove a b z).mp dep⟩

#assert_proof_axioms uniformRead
#assert_proof_axioms uniformAddress
#assert_proof_axioms uniformPair
#print axioms uniformPair
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
