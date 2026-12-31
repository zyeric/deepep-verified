import AMJoinNeeded

/-! An arbitrary subfamily of the decision edges can be
removed at once. All non-inspection causes, the entire original
physical graph, admissible calendars and all read data survive.
The lost decisions vanish even in the joint execution. -/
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


open _root_.W2.Stream (load)
local notation "model0" => W2.Rise.model u fit h done

structure Variation (z : Supplied u fit h done) (p : Posting v)
    (F : Checks p → z.source.g.E) (U : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) (Y : Execution (Carrier z p) Nat) : Prop where
  ordinary : Running z p (steps u h.cold p) X
  retained : Running z p (retain u h.cold n U) X
  joint : Whole z p (retain u h.cold n U) X F Y
  past : ∀ k, Past Y (Live z p k)
  clocks : ∀ C, Joint z p C X ↔ ∀ t, C t → ByRead p t ∧ GateTest v n t
  decision : ∀ i j, Decision p n i j → (X.cause i j ↔ U i j)
  paired : ∀ d, ∀ x : Visit v d n, ∀ f,
    Y.cause (.inr (probe x p)) (node z p x (.load f)) ↔ U (probe x p).val (load p x.issue f)
  data : let Y₀ := combined z p (witness z p) F
         Y₀.readsFrom = Y.readsFrom ∧ Y₀.readValue = Y.readValue ∧ Y₀.coherence = Y.coherence
  smallest : ∀ W, Running z p (retain u h.cold n U) W →
    Realizes z p z.source.g.x.cause W → ∀ i j, X.cause i j → W.cause i j

theorem variation (main : Endpoint model0) {F : Checks p → (model0).source.g.E}
    (binds : Bound model0 p F) (U : Event p → Event p → Prop) :
    Variation model0 p F U (pick model0 U) (combined model0 p (pick model0 U) F) := by
  obtain ⟨active0,basic,agree,down⟩ := runs U main
  have fixed0 := onGraph main
  have joined0 := whole fixed0 binds active0 agree
  refine ⟨basic,active0,joined0,fun k => (past_iff fixed0 F active0 agree).mpr (down k),
    clockFamily U main,fun _ _ => selected_iff U main,?_,fixedData fixed0 binds active0 joined0,
    fun _ act ok _ _ => leastCauses U act ok⟩
  intro d x f
  let a : Channel.Port v n := ⟨d,x,.data (.rdma f)⟩
  exact (joined0.logical (probe x p).val (load p x.issue f) (.inr (probe x p))
    (.inl ((model0).source.m d |>.read x.row (.rdma f))) rfl (Channel.Image.rd a)).symm.trans
    (selected_iff U main (.copy x f))

def exceptOne (i j a b : Event p) := a = i → b ≠ j

theorem removeOne (main : Endpoint model0) {F : Checks p → (model0).source.g.E}
    (binds : Bound model0 p F) {d : D} (x : Visit v d n) (f : CommVerify.DeepEP.Normal.F) :
    let i := (probe x p).val
    let j := load p x.issue f
    let U := exceptOne i j
    ¬ Enforces model0 p (retain u h.cold n U) ∧
    ∃ X Y, Variation model0 p F U X Y ∧ ¬ X.cause i j ∧
      ¬ Y.cause (.inr (probe x p)) (node model0 p x (.load f)) ∧
      ∀ a b, Decision p n a b → (a ≠ i ∨ b ≠ j) → X.cause a b := by
  intro a b U
  have proof := variation main binds U
  have no : ¬ U a b := fun t => t rfl rfl
  refine ⟨fun yes => no ((toggle_iff main U).mp yes a b (.copy x f)),_,_,proof,
    fun edge => no ((proof.decision a b (.copy x f)).mp edge),
    fun edge => no ((proof.paired d x f).mp edge),?_⟩
  rintro i j dec (ne|ne)
  · exact (proof.decision i j dec).mpr (fun eq => (ne eq).elim)
  exact (proof.decision i j dec).mpr (fun _ => ne)

#assert_proof_axioms variation
#assert_proof_axioms removeOne
#print axioms removeOne
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
