import AMDelay

/-! The unrestricted clock exposes both sides of the deadline.
The original microstep convention puts a deposit at 3 and a take at 0.
The weak clock for whole control cuts will be treated separately. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Access Consistent)
open CommVerify.DeepEP.Normal (F Use)
open EveningC.SerialCut (prior program execution combine)
open _root_.W2.Open (Intervals)
open _root_.W2.Stream (Posting Issue Ended Event Place Owner deposit pull take
  byCut buffer peers tiles outputs)
open _root_.W2.Mask (Backed)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B} (a : ∀ d, Direct.Bytes B d)
  (cold : v.state 0 = Pair.initial B) (p : Posting v) (tick : Issue v → Nat)
local notation "base" => _root_.W2.Stream.trace a cold p
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

def rawPeers : EveningC.SerialCut.Schedule ((p.Written × F) ⊕ (Ended v × Use)) (Owner × Nat × F) :=
  { (peers a cold p).ops with
    time := Sum.elim (fun x => (2*tick x.1.val,3)) (peers a cold p).get }

noncomputable def raw : EveningC.SerialCut.Schedule (Event p) Place :=
  combine (_root_.W2.Open.Joint.both v a) (combine (buffer a v).ops
    (combine (rawPeers a cold p tick) (combine (tiles a v).ops (outputs a v).ops)))

local notation "retimed" => raw a cold p tick

theorem slowRaw (h : Delay p tick) : slow a cold p tick h = retimed := rfl

theorem rawLaunch (x : p.Written) (f : F) :
    prior retimed (pull p x.val f) (deposit p x f) ↔ x.val.start ≤ tick x.val := by
  change EveningC.SerialCut.lt (2*x.val.start,2) (2*tick x.val,3) ↔ _
  unfold EveningC.SerialCut.lt
  omega

theorem rawSupply (e : Ended v) (t : Use) :
    prior retimed (deposit p (p.done e) t.field) (take p e t) ↔ tick e.issue < e.last := by
  change EveningC.SerialCut.lt (2*tick e.issue,3) (2*e.last,0) ↔ _
  unfold EveningC.SerialCut.lt
  omega

theorem rawReverse (e : Ended v) (t : Use) :
    prior retimed (take p e t) (deposit p (p.done e) t.field) ↔ e.last ≤ tick e.issue := by
  change EveningC.SerialCut.lt (2*e.last,0) (2*tick e.issue,3) ↔ _
  unfold EveningC.SerialCut.lt
  omega

theorem rawDepends_iff :
    (∀ i j, Depends p i j → prior retimed i j) ↔ ∀ i, p.sent i → i.start ≤ tick i := by
  constructor
  · intro all i sent
    let x : p.Written := ⟨i,sent⟩
    exact (rawLaunch a cold p tick x .domain).mp (all _ _ (.post x .domain))
  intro lower i j d
  cases d with
  | input => exact .inr ⟨rfl,Nat.lt_succ_self 0⟩
  | post x f => exact (rawLaunch a cold p tick x f).mpr (lower _ x.property)
  | save => exact .inr ⟨rfl,Nat.succ_pos _⟩
  | arg => exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  | operand => exact .inr ⟨rfl,Nat.succ_pos _⟩

theorem delay_iff :
    Delay p tick ↔ Intervals retimed ∧ ∀ i j, Depends p i j → prior retimed i j := by
  rw [rawDepends_iff]
  constructor
  · intro h
    exact ⟨slowSpans a cold p tick h,h.lower⟩
  rintro ⟨ints,lower⟩
  refine ⟨lower,?_⟩
  intro e
  exact (rawSupply a cold p tick e (.x 0)).mp (ints.spans (take p e (.x 0)) rfl).supply

/-- It is also necessary and sufficient that the *old* local basis and
the five dependency classes all run forward under the new microclock. -/
theorem delay_links :
    Delay p tick ↔ ∀ i j, basis (program base) i j ∨ Depends p i j → prior retimed i j := by
  constructor
  · intro h i j step
    rcases step with local0|dep
    · rw [← slowBasis a cold p tick h] at local0
      exact local0.1.1
    exact slowDepends a cold p tick h dep
  intro all
  refine ⟨(rawDepends_iff a cold p tick).mp (fun i j dep => all i j (.inr dep)),?_⟩
  intro e
  apply (rawSupply a cold p tick e (.x 0)).mp
  apply all
  exact .inl ((basis_source (i := deposit p (p.done e) (Use.x 0).field)
    (j := take p e (.x 0)) (_root_.W2.Stream.spans a cold p) rfl).mpr rfl)

/-- The strict upper bound is needed even when the two accesses have
the same first time coordinate. At equality the unchanged microsteps
force the exact opposite edge and exclude this actual source. -/
theorem rawFuture (e : Ended v) (t : Use) (late : e.last ≤ tick e.issue)
    {X : Execution (Event p) Nat} (ok : Consistent (program retimed) X) :
    X.readsFrom (take p e t) ≠ deposit p (p.done e) t.field :=
  ok.noFutureSource rfl (ok.programOrderCausal ((rawReverse a cold p tick e t).mpr late))

theorem rawTaken (e : Ended v) (t : Use) (k : Nat) :
    byCut retimed k (take p e t) ↔ e.last < k := by
  constructor
  · intro live
    have early := live.2
    change 2*e.last < 2*k at early
    omega
  intro before
  refine ⟨?_,?_⟩
  · change Access.read ≠ .other
    decide
  change 2*e.last < 2*k
  omega

theorem rawPosted (x : p.Written) (f : F) (k : Nat) :
    byCut retimed k (deposit p x f) ↔ tick x.val < k := by
  constructor
  · intro live
    have early := live.2
    change 2*tick x.val < 2*k at early
    omega
  intro before
  refine ⟨?_,?_⟩
  · change Access.write ≠ .other
    decide
  change 2*tick x.val < 2*k
  omega

/-- At the coarse cut, only a live take needs a retimed source. This
checks the original RF of X even if no valid serial clock exists. -/
theorem rawBacked (k : Nat) {X : Execution (Event p) Nat}
    (sources : ∀ r, (base).access r = .read → X.readsFrom r = (base).fromWrite r) :
    Backed (program retimed) X (byCut retimed k) ↔
      ∀ e : Ended v, e.last < k → tick e.issue < k := by
  constructor
  · intro back e early
    have keep := back (take p e (.x 0)) ((rawTaken a cold p tick e (.x 0) k).mpr early) rfl
    rw [sources (take p e (.x 0)) rfl] at keep
    exact (rawPosted a cold p tick (p.done e) (Use.x 0).field k).mp keep
  have old := _root_.W2.Stream.spans a cold p
  have back : Backed (program base) (execution base) (byCut base k) :=
    (_root_.W2.Mask.exactRestriction old.consistent).mp (_root_.W2.Stream.restriction old k)
  intro due r live rd
  rw [sources r rd]
  rcases r with left | buf | (x|⟨e,t⟩) | rest
  · exact back (.inl left) live rd
  · exact back (.inr (.inl buf)) live rd
  · contradiction
  · exact (rawPosted a cold p tick (p.done e) t.field k).mpr
      (due e ((rawTaken a cold p tick e t k).mp live))
  exact back (.inr (.inr (.inr rest))) live rd

/-- Delaying past a take, rather than merely tying its whole tick,
breaks the first possible RF-backed restriction for any PO. -/
theorem rawMissing (e : Ended v) (t : Use) (late : e.last < tick e.issue)
    (R : Event p → Event p → Prop) {X : Execution (Event p) Nat}
    (source : X.readsFrom (take p e t) = deposit p (p.done e) t.field) :
    ¬ Consistent (maskP (ordered (program retimed) R) (byCut retimed (e.last+1)))
      (maskX X (byCut retimed (e.last+1))) := by
  intro good
  have seen := (rawTaken a cold p tick e t (e.last+1)).mpr (Nat.lt_succ_self _)
  have used := (_root_.W2.Mask.wr.mp (good.rfIsWrite (r := take p e t)
    (_root_.W2.Mask.rd.mpr ⟨seen,rfl⟩))).1
  change byCut retimed (e.last+1) (X.readsFrom (take p e t)) at used
  rw [source] at used
  exact Nat.not_lt_of_ge late ((rawPosted a cold p tick (p.done e) t.field (e.last+1)).mp used)

#assert_proof_axioms slowRaw
#assert_proof_axioms rawLaunch
#assert_proof_axioms rawSupply
#assert_proof_axioms rawReverse
#assert_proof_axioms rawDepends_iff
#assert_proof_axioms delay_iff
#assert_proof_axioms delay_links
#assert_proof_axioms rawFuture
#assert_proof_axioms rawTaken
#assert_proof_axioms rawPosted
#assert_proof_axioms rawBacked
#assert_proof_axioms rawMissing
#print axioms delay_links
#print axioms rawBacked
end Q1.Progress.Output.Dispatch.Late.Night.AM
