import AMReadGuard

/-! A restriction is consistent exactly when it retains the actual
sources of its live reads. Universally over executions of a chronological
PO, each same-cell writer outside the cut must be reached from every
inside read. Necessity changes one RF choice, retaining both orders. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
open _root_.W2.Stream (byCut active)
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {R : E → E → Prop} {X : Execution E Nat} {r w : E} {k : Nat}

def Valid (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop)
    (X : Execution E Nat) (k : Nat) :=
  Consistent (maskP (ordered (program s) R) (byCut s k)) (maskX X (byCut s k))

def Straddles (s : EveningC.SerialCut.Schedule E A) (k : Nat) (r w : E) :=
  s.access r = .read ∧ s.access w = .write ∧ s.addr w = s.addr r ∧
    stamp s r < k ∧ k ≤ stamp s w

def Later (s : EveningC.SerialCut.Schedule E A) (r w : E) :=
  s.access r = .read ∧ s.access w = .write ∧ s.addr w = s.addr r ∧ stamp s r < stamp s w

def ClosedAt (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) (k : Nat) :=
  ∀ X, Consistent (ordered (program s) R) X → Valid s R X k

def ClosedAll (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) :=
  ∀ X, Consistent (ordered (program s) R) X → ∀ k, Valid s R X k

theorem Later.earlier (gap : Later s r w) : prior s r w := by
  have time := gap.2.2.2
  unfold stamp at time
  exact .inl (by omega)

theorem Straddles.later (pair : Straddles s k r w) : Later s r w :=
  ⟨pair.1,pair.2.1,pair.2.2.1,Nat.lt_of_lt_of_le pair.2.2.2.1 pair.2.2.2.2⟩

theorem window (span : Intervals s) (ok : Consistent (ordered (program s) R) X)
    (rd : s.access r = .read) (wr : s.access w = .write) (src : X.readsFrom r = w)
    (others : Others (least s R) X r) (k : Nat) :
    Valid s R X k ↔ (stamp s r < k → stamp s w < k) := by
  have left : active s r := by unfold active; rw [rd]; decide
  have right : active s w := by unfold active; rw [wr]; decide
  unfold Valid
  rw [_root_.W2.Mask.exactRestriction ok]
  constructor
  · intro kept hit
    have covered := kept r ((inside left).mpr hit) rd
    rw [src] at covered
    exact (inside right).mp covered
  intro one i live read
  by_cases eq : i = r
  · subst i
    rw [src]
    exact (inside right).mpr (one ((inside left).mp live))
  rw [(others i eq).1]
  exact (_root_.W2.Mask.exactRestriction span.consistent).mp
    (_root_.W2.Stream.restriction span k) i live read

structure Failure (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop)
    (r w : E) (X : Execution E Nat) : Prop where
  late : Later s r w
  base : Consistent (ordered (program s) R) (least s R)
  clean : ∀ k, Valid s R (least s R) k
  consistent : Consistent (ordered (program s) R) X
  orders : FixedOrders (least s R) X
  others : Others (least s R) X r
  source : X.readsFrom r = w
  value : X.readValue r = s.value w
  wrong : X.readsFrom r ≠ s.fromWrite r
  past : NoBack s X
  cuts : ∀ k, Valid s R X k ↔ (stamp s r < k → stamp s w < k)
  missed : ¬ Timely s X

theorem broken (span : Intervals s) (sub : ∀ i j, R i j → prior s i j)
    (late : Later s r w) (miss : ¬ Chain R r w) : ∃ X, Failure s R r w X := by
  have base := Deps.anyLeast span sub
  obtain ⟨Y,orders,others,ok,src,val⟩ :=
    futureSource span sub late.1 late.2.1 late.2.2.1 late.earlier miss
  have clean : ∀ k, Valid s R (least s R) k := fun k =>
    (_root_.W2.Mask.exactRestriction base).mpr
      ((_root_.W2.Mask.exactRestriction span.consistent).mp (_root_.W2.Stream.restriction span k))
  have past : NoBack s Y := by
    unfold NoBack
    rw [orders.1]
    exact least_time sub
  refine ⟨Y,late,base,clean,ok,orders,others,src,val,?_,past,
    window span ok late.1 late.2.1 src others,?_⟩
  · intro eq
    have early := (span.spans _ late.1).supply
    rw [eq.symm.trans src] at early
    exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans late.earlier early)
  intro timely
  have back := timely r late.1
  rw [src] at back
  exact Nat.not_lt_of_ge back late.2.2.2

theorem Failure.invalid (h : Failure s R r w X) (pair : Straddles s k r w) :
    ¬ Valid s R X k :=
  fun good => Nat.not_lt_of_ge pair.2.2.2.2 ((h.cuts k).mp good pair.2.2.2.1)

theorem forceCut (ok : Consistent (ordered (program s) R) X)
    (reach : ∀ i j, Straddles s k i j → Chain R i j) : Valid s R X k := by
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro i live rd
  have wr : s.access (X.readsFrom i) = .write := ok.rfIsWrite rd
  have on0 : active s (X.readsFrom i) := by unfold active; rw [wr]; decide
  apply (inside on0).mpr
  by_cases hit : stamp s (X.readsFrom i) < k
  · exact hit
  have path := reach i (X.readsFrom i)
    ⟨rd,wr,ok.rfSameAddress rd,(inside live.1).mp live,Nat.le_of_not_lt hit⟩
  exact (ok.noFutureSource rd (path.causal ok) rfl).elim

theorem at_iff (span : Intervals s) (sub : ∀ i j, R i j → prior s i j) (k : Nat) :
    ClosedAt s R k ↔ ∀ r w, Straddles s k r w → Chain R r w := by
  refine ⟨?_,fun reach _ ok => forceCut ok reach⟩
  intro law r w pair
  apply Classical.byContradiction
  intro miss
  obtain ⟨X,h⟩ := broken span sub pair.later miss
  exact h.invalid pair (law X h.consistent)

theorem all_iff (span : Intervals s) (sub : ∀ i j, R i j → prior s i j) :
    ClosedAll s R ↔ ∀ r w, Later s r w → Chain R r w := by
  constructor
  · intro law r w pair
    exact (at_iff span sub (stamp s r + 1)).mp (fun X ok => law X ok _) r w
      ⟨pair.1,pair.2.1,pair.2.2.1,Nat.lt_succ_self _,pair.2.2.2⟩
  exact fun reach _ ok _ => forceCut ok (fun i j h => reach i j h.later)

theorem timely_iff (span : Intervals s) (sub : ∀ i j, R i j → prior s i j) :
    (∀ X, Consistent (ordered (program s) R) X → Timely s X) ↔
    ∀ r w, Later s r w → Chain R r w := by
  rw [← all_iff span sub]
  exact ⟨fun all X ok => (valid_iff ok (s := s) rfl).mpr (all X ok),
    fun all X ok => (valid_iff ok (s := s) rfl).mp (all X ok)⟩

#assert_proof_axioms Later.earlier
#assert_proof_axioms Straddles.later
#assert_proof_axioms window
#assert_proof_axioms broken
#assert_proof_axioms Failure.invalid
#assert_proof_axioms forceCut
#assert_proof_axioms at_iff
#assert_proof_axioms all_iff
#assert_proof_axioms timely_iff
#print axioms all_iff
#print axioms at_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
