import AMDepEquivalent

/-! Erase one dependency from any generating presentation between
links and flow. All local observations remain correct, including the
cuts of the actual execution. On the original flow pairs the least
cause loses exactly this one pair. The first distinguishing cut is
one tick past the destination's stamp. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.EventGraph (Consistent Execution)
open EveningC.SerialCut (program execution)
open _root_.W2.Stream (Event Posting byCut Ended)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {a b : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem reducedCut (sub : ∀ i j, R i j → flow u cold p i j)
    (g : Generates u cold p R) {k : Nat} {X : Execution (Event p) Nat}
    (ok : Consistent (maskP (ordered (program sch) R) (byCut sch k)) X) :
    FixedReads (maskP (ordered (program sch) R) (byCut sch k)) sch X ∧
    ∀ e : Ended v, e.last < k → ∀ t w f,
      Path u p (maskP (ordered (program sch) R) (byCut sch k)) X e t w f := by
  have full := ((allCuts_iff u cold p sub).mpr g k X).mp ok
  have cover : Covers (maskP (program sch) (byCut sch k)) X.cause :=
    ((flowCover u cold p).mask (byCut sch k)).causal full
  refine ⟨cutReads u cold (R := restricted R (byCut sch k)) ok cover,?_⟩
  intro e done t w f
  apply cutPath u cold (R := restricted R (byCut sch k)) ok cover _ e done t w f
  intro i j d top
  exact full.programOrderCausal ⟨depsInside u cold p d top,top,.inr d⟩

theorem onset (sub : ∀ x y, R x y → flow u cold p x y) (g : Generates u cold p R)
    (a b : Event p) (k : Nat) :
    SameOn u cold p (dropPair R a b) (byCut sch k) ↔
    (essential u cold p a b → k ≤ stamp sch b) := by
  rw [cut_iff u cold p (R := dropPair R a b) (fun x y h => sub x y h.1)]
  constructor
  · intro keep edge
    have on0 := flowLive u cold p (included u cold p a b edge)
    exact Nat.le_of_not_gt (fun hit => (keep a b edge ((inside on0).mpr hit)).2 rfl rfl)
  intro late i j edge top
  refine ⟨(minimal u cold p sub).mp g i j edge,?_⟩
  intro eq1 eq2
  subst i j
  exact Nat.not_lt_of_ge (late edge) ((inside top.1).mp top)

structure Loss (R : Event p → Event p → Prop) (a b : Event p) : Prop where
  required : essential u cold p a b
  removed : ¬ dropPair R a b a b
  forced : ∀ X, Consistent (ordered (program sch) R) X → X.cause a b
  correct : LocalRun u cold (dropPair R a b) (least sch (dropPair R a b))
  family : FamilyAt u cold (dropPair R a b) (least sch (dropPair R a b))
  fixed : (least sch (dropPair R a b)).readsFrom = (execution sch).readsFrom ∧
    (least sch (dropPair R a b)).readValue = (execution sch).readValue ∧
    (least sch (dropPair R a b)).coherence = (execution sch).coherence
  leastCause : ∀ X, Consistent (ordered (program sch) (dropPair R a b)) X →
    ∀ i j, (least sch (dropPair R a b)).cause i j → X.cause i j
  missing : ¬ (least sch (dropPair R a b)).cause a b
  exactOnFlow : ∀ i j, flow u cold p i j →
    ((least sch (dropPair R a b)).cause i j ↔ (i = a → j ≠ b))
  classes : ∀ k, SameOn u cold p (dropPair R a b) (byCut sch k) ↔ k ≤ stamp sch b
  actual : ∀ k, Consistent (maskP (ordered (program sch) (flow u cold p)) (byCut sch k))
      (maskX (least sch (dropPair R a b)) (byCut sch k)) ↔ k ≤ stamp sch b

theorem loss (sub : ∀ i j, R i j → flow u cold p i j)
    (incl : ∀ i j, links u cold p i j → R i j)
    (dep : Depends p a b) (keep : ¬ Shortcut p a b) : Loss u cold p R a b := by
  let T := dropPair R a b
  have key : essential u cold p a b := ⟨.inr dep,keep⟩
  have smaller : ∀ i j, T i j → flow u cold p i j := fun i j h => sub i j h.1
  have before := chronological u cold p smaller
  have absent : ¬ Chain T a b :=
    fun path => (direct u cold p dep keep T smaller path).2 rfl rfl
  have retain : ∀ i j, basis (program sch) i j → T i j := by
    intro i j loc
    refine ⟨incl i j (.inl loc),?_⟩
    intro x y
    subst i j
    exact (depActive u cold p dep).2.2 loc.1.2.1
  have cov := basis_generates (Clocked.serial sch) (trace_ranked u.bytes cold p) retain
  have ok := anyLeast (_root_.W2.Stream.spans u.bytes cold p) before
  have run := runOf u cold ok cov
  have gen : Generates u cold p R := fun i j h => .edge (incl i j h)
  have classes (k) : SameOn u cold p T (byCut sch k) ↔ k ≤ stamp sch b :=
    (onset u cold p sub gen a b k).trans ⟨fun h => h key,fun h _ => h⟩
  refine ⟨key,fun h => h.2 rfl rfl,fun _ h => h.programOrderCausal (incl a b key.1),
    run,run.clock.mpr (least_time before),⟨rfl,rfl,rfl⟩,
    fun _ good _ _ h => Chain.causal h good,absent,?_,classes,?_⟩
  · intro i j edge
    constructor
    · intro path x y
      subst i j
      exact absent path
    intro kept
    rcases edge with loc|d
    · exact cov i j loc
    exact Chain.edge (R := T) ⟨incl i j (.inr d),kept⟩
  intro k
  constructor
  · intro full
    apply Nat.le_of_not_gt
    intro earlier
    have top : byCut sch k b := (inside (depActive u cold p dep).2.1).mpr earlier
    have edge := full.programOrderCausal (a := a) (b := b)
      ⟨depsInside u cold p dep top,top,.inr dep⟩
    exact absent edge.2.2
  exact fun early => ((classes k).mpr early _).mp (run.cuts k)

#assert_proof_axioms reducedCut
#assert_proof_axioms onset
#assert_proof_axioms loss
#print axioms loss
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
