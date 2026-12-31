import AMReuseCases
import AMKernel

/-! Order all forward-in-time pairs within each address or moving up
the data path. All five dependency classes move strictly up. Omitting
one adjacent pair in a cell leaves this order transitive, so even the
full collection of remaining flow edges cannot repair that pair. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program execution prior trans irrefl)
open _root_.W2.Stream (Event Posting Place byCut active)
set_option maxRecDepth 65536
set_option maxHeartbeats 17000000

def level : Place → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr _))) => 4

section
variable {E : Type} {s : EveningC.SerialCut.Schedule E Place} {a b i j k : E}

def stages (s : EveningC.SerialCut.Schedule E Place) (i j : E) :=
  prior s i j ∧ (s.addr i = s.addr j ∨ level (s.addr i) < level (s.addr j))

def dropPair (R : E → E → Prop) (a b i j : E) := R i j ∧ (i = a → j ≠ b)

def staged (s : EveningC.SerialCut.Schedule E Place) := recause (execution s) (stages s)

def adjust (s : EveningC.SerialCut.Schedule E Place) (a b : E) (X : Execution E Nat) :=
  recause X (dropPair (stages s) a b)

theorem stages_le (edge : stages s i j) : level (s.addr i) ≤ level (s.addr j) :=
  edge.2.elim (fun eq => Nat.le_of_eq (congrArg level eq)) Nat.le_of_lt

theorem stages_trans (x : stages s i j) (y : stages s j k) : stages s i k := by
  refine ⟨trans x.1 y.1,?_⟩
  rcases x.2 with eq|lt
  · rw [eq]
    exact y.2
  exact .inr (Nat.lt_of_lt_of_le lt (stages_le y))

theorem retained_trans (same : s.addr a = s.addr b) (adj : Adjacent s a b)
    (x : dropPair (stages s) a b i j) (y : dropPair (stages s) a b j k) :
    dropPair (stages s) a b i k := by
  refine ⟨stages_trans x.1 y.1,?_⟩
  intro left right
  subst i k
  rcases x.1.2 with eq|lt
  · exact adj j eq.symm x.1.1 y.1.1
  have back := stages_le y.1
  rw [← same] at back
  exact Nat.not_lt_of_ge back lt

end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem climbs {i j : Event p} (d : Depends p i j) :
    level ((sch).addr i) < level ((sch).addr j) := by
  cases d with
  | input => exact (show 0 < 1 by decide)
  | post => exact (show 1 < 2 by decide)
  | save => exact (show 2 < 3 by decide)
  | arg => exact (show 3 < 4 by decide)
  | operand => exact (show 2 < 4 by decide)

theorem flowStages {i j : Event p} (d : flow u cold p i j) : stages sch i j := by
  rcases d with local0|dep
  · exact ⟨local0.1,.inl local0.2.1⟩
  exact ⟨depTime u cold p dep,.inr (climbs u cold p dep)⟩

theorem staged_ok : Consistent (ordered (program sch) (flow u cold p)) (staged sch) := by
  have span := _root_.W2.Stream.spans u.bytes cold p
  apply revise (P := program sch) (X := execution sch) (R := (program sch).programOrder)
    (S := flow u cold p) (T := stages sch) span.consistent
  · exact fun _ _ h => flowStages u cold p h
  · exact fun _ _ rel => False.elim rel
  · exact fun x y => stages_trans x y
  · exact fun i e => irrefl ((sch).time i) e.1
  exact fun _ _ e _ => e.1

theorem stagedPaths :
    LocalRun u cold (flow u cold p) (staged sch) ∧
    Paths u cold (flow u cold p) (staged sch) ∧
    FamilyAt u cold (flow u cold p) (staged sch) := by
  obtain ⟨run,paths0⟩ := withFlow u cold (p := p) (staged_ok u cold p)
  have timed : NoBack sch (staged sch) := by
    apply past_iff.mp
    intro k i j e
    exact (_root_.W2.Stream.family (_root_.W2.Stream.spans u.bytes cold p)).past k i j
      ⟨e.1,e.2.1,e.2.2.1⟩
  exact ⟨run,paths0,run.clock.mpr timed⟩

variable {a b r old new : Event p} {X : Execution (Event p) Nat}

theorem adjust_ok (loc : (sch).addr a = (sch).addr b) (adj : Adjacent sch a b)
    (priorOK : Consistent (without sch a b) X)
    (exact0 : ∀ i j, X.cause i j ↔ (baseline sch a b).cause i j) :
    Consistent (ordered (program sch) (dropPair (flow u cold p) a b)) (adjust sch a b X) := by
  apply revise (P := program sch) (X := X) (R := minusOne (program sch) a b)
    (S := dropPair (flow u cold p) a b) (T := dropPair (stages sch) a b) priorOK
  · exact fun _ _ e => ⟨flowStages u cold p e.1,e.2⟩
  · exact fun _ _ rel => False.elim rel
  · exact fun x y => retained_trans loc adj x y
  · exact fun i e => irrefl ((sch).time i) e.1.1
  exact fun i j e c => (exact0 i j).mpr ⟨⟨e.1.1,c.1⟩,e.2⟩

def ValidFlowCut (a b : Event p) (Y : Execution (Event p) Nat) (k : Nat) :=
  Consistent (maskP (ordered (program sch) (dropPair (flow u cold p) a b)) (byCut sch k))
    (maskX Y (byCut sch k))

structure Erasure (a b r old new : Event p) (Y : Execution (Event p) Nat) : Prop where
  positive : Consistent (ordered (program sch) (flow u cold p)) (staged sch)
  paths : LocalRun u cold (flow u cold p) (staged sch) ∧
    Paths u cold (flow u cold p) (staged sch) ∧ FamilyAt u cold (flow u cold p) (staged sch)
  key : basis (program sch) a b
  blocked : ¬ Chain (dropPair (flow u cold p) a b) a b
  reduced : ∀ R : Event p → Event p → Prop,
    (∀ i j, R i j → dropPair (flow u cold p) a b i j) → ¬ Generates u cold p R
  base : Consistent (ordered (program sch) (dropPair (flow u cold p) a b))
    (adjust sch a b (execution sch))
  before : ∀ k, ValidFlowCut u cold p a b (adjust sch a b (execution sch)) k
  changed : Consistent (ordered (program sch) (dropPair (flow u cold p) a b)) Y
  onLinks : Consistent (ordered (program sch) (dropPair (links u cold p) a b)) Y
  exactCause : ∀ i j, Y.cause i j ↔ (staged sch).cause i j ∧ (i = a → j ≠ b)
  dependencies : ∀ i j, Depends p i j → dropPair (flow u cold p) a b i j ∧ Y.cause i j
  fixed : FixedOrders (adjust sch a b (execution sch)) Y
  rest : Others (execution sch) Y r
  expected : (execution sch).readsFrom r = old
  picked : Y.readsFrom r = new
  wrong : Y.readsFrom r ≠ old
  value : Y.readValue r = (sch).value new
  restore : ∀ Z, Consistent (ordered (program sch) (links u cold p)) Z → Z.readsFrom r = old
  timed : NoBack sch Y
  cuts : ∀ k, ValidFlowCut u cold p a b Y k ↔ (byCut sch k r → byCut sch k new)

theorem strengthen (h : Changed sch a b r old new X) :
    Erasure u cold p a b r old new (adjust sch a b X) := by
  let Y := adjust sch a b X
  have ok := adjust_ok u cold p h.original.2.1 h.adjacent h.good h.exactCause
  have base := adjust_ok u cold p h.original.2.1 h.adjacent h.base (fun _ _ => Iff.rfl)
  have key : basis (program sch) a b := by
    refine ⟨h.original,?_⟩
    rintro ⟨i,l,r0⟩
    exact h.adjacent i l.2.1.symm l.1 r0.1
  have block : ¬ Chain (dropPair (flow u cold p) a b) a b :=
    fun c => (c.causal ok).2 rfl rfl
  have smaller : ∀ i j, dropPair (links u cold p) a b i j → dropPair (flow u cold p) a b i j :=
    fun _ _ e => ⟨e.1.imp_left And.left,e.2⟩
  have low : Consistent (ordered (program sch) (dropPair (links u cold p) a b)) Y :=
    weaken (P := ordered (program sch) (dropPair (flow u cold p) a b))
      (R := dropPair (links u cold p) a b) smaller ok
  have span := _root_.W2.Stream.spans u.bytes cold p
  have before (k) : ValidFlowCut u cold p a b (adjust sch a b (execution sch)) k :=
    (_root_.W2.Mask.exactRestriction base).mpr
      ((_root_.W2.Mask.exactRestriction h.base).mp (h.reference k))
  refine ⟨staged_ok u cold p,stagedPaths u cold p,key,block,
    fun _ sub g => block ((g a b (.inl key)).enlarge sub),base,before,ok,low,fun _ _ => Iff.rfl,
    ?_,⟨rfl,h.orders.2⟩,h.others,h.correct,h.source,
    fun eq => h.wrong (eq.trans h.correct.symm),h.loaded,?_,?_,?_⟩
  · intro i j dep
    have kept : dropPair (flow u cold p) a b i j := by
      refine ⟨.inr dep,?_⟩
      intro x y
      subst i j
      exact (depActive u cold p dep).2.2 h.original.2.1
    exact ⟨kept,ok.programOrderCausal kept⟩
  · intro Z law
    have cover := generated u cold (linksGenerate u cold p)
    have forced := restore_cause (Clocked.serial sch)
      (X := Z) (R := links u cold p) (fun i j e => (cover i j e).causal law) law
    exact (span.fixed forced h.read).1.trans h.correct
  · apply past_iff.mp
    intro k i j e
    exact (_root_.W2.Stream.family span).past k i j ⟨e.1,e.2.1,e.2.2.1.1⟩
  intro k
  exact (_root_.W2.Mask.exactRestriction (s := byCut sch k) ok).trans
    (((_root_.W2.Mask.exactRestriction (s := byCut sch k) h.good).symm).trans (h.check k))

#assert_proof_axioms stages_le
#assert_proof_axioms stages_trans
#assert_proof_axioms retained_trans
#assert_proof_axioms climbs
#assert_proof_axioms flowStages
#assert_proof_axioms staged_ok
#assert_proof_axioms stagedPaths
#assert_proof_axioms adjust_ok
#assert_proof_axioms strengthen
#print axioms strengthen
end Q1.Progress.Output.Dispatch.Late.Night.AM.Reuse
