import DOrder
import DSchedule
import W2Mask

/-! Thin an order witness to exactly the old causes, selected edges
and their transitive consequences. A pre-existing Order only bounds
the proof, it does not become the new cause relation. -/
namespace Q1.Progress.Output.Dispatch.W2PO
open CommVerify.EventGraph
open _root_.W2.Mask
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

inductive Hull {E : Type} (old edge : E → E → Prop) : E → E → Prop
  | keep {i j} : old i j → Hull old edge i j
  | add {i j} : edge i j → Hull old edge i j
  | trans {i j k} : Hull old edge i j → Hull old edge j k → Hull old edge i k

namespace Hull
variable {E : Type} {old edge : E → E → Prop} {i j : E}

theorem least (R : E → E → Prop)
    (keepOld : ∀ i j, old i j → R i j)
    (keepEdge : ∀ i j, edge i j → R i j)
    (step : ∀ i j k, R i j → R j k → R i k) (h : Hull old edge i j) : R i j := by
  induction h with
  | keep h => exact keepOld _ _ h
  | add h => exact keepEdge _ _ h
  | trans _ _ l r => exact step _ _ _ l r

def Within (s : E → Prop) (R : E → E → Prop) : E → E → Prop :=
  fun i j => s i ∧ s j ∧ R i j

/-- Generate then restrict, or restrict both generators then close.
A path ending inside a past-closed cut cannot leave the cut. -/
theorem within (s : E → Prop)
    (past : ∀ i j, Hull old edge i j → s j → s i) :
    Within s (Hull old edge) i j ↔ Hull (Within s old) (Within s edge) i j := by
  constructor
  · have restrictPath : ∀ a b, Hull old edge a b → s b →
        Hull (Within s old) (Within s edge) a b := by
      intro a b e
      induction e with
      | keep h => exact fun live => .keep ⟨past _ _ (.keep h) live,live,h⟩
      | add h => exact fun live => .add ⟨past _ _ (.add h) live,live,h⟩
      | trans _ right l r => exact fun live => .trans (l (past _ _ right live)) (r live)
    exact fun packed => restrictPath i j packed.2.2 packed.2.1
  · intro path
    induction path with
    | keep h => exact ⟨h.1,h.2.1,.keep h.2.2⟩
    | add h => exact ⟨h.1,h.2.1,.add h.2.2⟩
    | trans _ _ a b => exact ⟨a.1,b.2.1,.trans a.2.2 b.2.2⟩
end Hull

structure Trim {g : Graph} (p : Order g) where
  edge : g.E → g.E → Prop
  bounded : ∀ {i j}, edge i j → p.x.cause i j

namespace Trim
variable {g : Graph} {p : Order g} (r : Trim p)

def x : Execution g.E Nat := { g.x with cause := Hull g.x.cause r.edge }

theorem upper {i j} (h : r.x.cause i j) : p.x.cause i j :=
  Hull.least p.x.cause (fun _ _ h => Or.inl h) (fun _ _ h => r.bounded h)
    (fun _ _ _ a b => p.valid.causeTrans a b) h

theorem sameLocation {i j} (eq : g.p.address i = g.p.address j) :
    r.x.cause i j ↔ g.x.cause i j :=
  ⟨fun h => (p.localCause eq).mp (r.upper h),Hull.keep⟩

theorem valid : Consistent g.p r.x where
  rfIsWrite := g.ok.rfIsWrite
  rfSameAddress := g.ok.rfSameAddress
  valueAgreement := g.ok.valueAgreement
  programOrderCausal po := .keep (g.ok.programOrderCausal po)
  directSyncCausal rd rel acq sc := .keep (g.ok.directSyncCausal rd rel acq sc)
  causeTrans a b := .trans a b
  causeIrrefl i h := p.valid.causeIrrefl i (r.upper h)
  coherenceTyped := g.ok.coherenceTyped
  coherenceTrans := g.ok.coherenceTrans
  coherenceIrrefl := g.ok.coherenceIrrefl
  coherenceTotal := g.ok.coherenceTotal
  causalWritesCoherent a b loc h :=
    p.valid.causalWritesCoherent a b loc (r.upper h)
  initializationCoherent := g.ok.initializationCoherent
  noCommunicationCycle := by
    intro i j h comm
    apply p.valid.noCommunicationCycle (r.upper h)
    cases comm with
    | readsFrom rd => exact .readsFrom rd
    | fromRead rd co => exact .fromRead rd co

abbrev graph : Graph := ⟨g.E,g.A,g.p,r.x,r.valid⟩

/-- The PO option is separate. Some users keep the old program. -/
def stamp : Schedule r.graph where
  extra := r.edge
  justified h := .add h

theorem least (Y : Execution g.E Nat) (ok : Consistent r.stamp.program Y)
    (keep : ∀ i j, g.x.cause i j → Y.cause i j) {i j}
    (h : r.x.cause i j) : Y.cause i j :=
  Hull.least Y.cause keep (fun _ _ e => ok.programOrderCausal (.inr e))
    (fun _ _ _ a b => ok.causeTrans a b) h

theorem past_iff (s : g.E → Prop) :
    Past r.x s ↔ Past g.x s ∧ (∀ i j, r.edge i j → s j → s i) := by
  constructor
  · intro h
    exact ⟨fun i j e => h i j (.keep e),fun i j e => h i j (.add e)⟩
  · rintro ⟨before,extra⟩ i j h
    exact Hull.least (fun i j => s j → s i) before extra
      (fun _ _ _ a b live => a (b live)) h

theorem exactPrefix (s : g.E → Prop) :
    (Consistent (program r.stamp.program s) (execution r.x s) ∧ Past r.x s) ↔
    Backed g.p g.x s ∧ Past g.x s ∧ ∀ i j, r.edge i j → s j → s i :=
  and_congr (exactRestriction r.stamp.consistent) (r.past_iff s)

theorem unchangedProgram (s : g.E → Prop) :
    (Consistent (program g.p s) (execution r.x s) ∧ Past r.x s) ↔
    Backed g.p g.x s ∧ Past g.x s ∧ ∀ i j, r.edge i j → s j → s i :=
  and_congr (exactRestriction r.valid) (r.past_iff s)

/-- At every natural-number cut, with an explicit event clock. Smaller
clock values may tie, so this is closure of sets, not strict sequencing. -/
theorem timed (t : g.E → Nat) :
    (∀ n, let s := fun i => t i ≤ n
          Consistent (program r.stamp.program s) (execution r.x s) ∧ Past r.x s) ↔
    (∀ i, g.p.access i = .read → t (g.x.readsFrom i) ≤ t i) ∧
    (∀ i j, g.x.cause i j → t i ≤ t j) ∧
    (∀ i j, r.edge i j → t i ≤ t j) := by
  constructor
  · intro h
    have each := fun n => (r.exactPrefix (fun i => t i ≤ n)).mp (h n)
    exact ⟨fun i rd => (each (t i)).1 i (Nat.le_refl _) rd,
      fun i j e => (each (t j)).2.1 i j e (Nat.le_refl _),
      fun i j e => (each (t j)).2.2 i j e (Nat.le_refl _)⟩
  · rintro ⟨rf,old,added⟩ n
    exact (r.exactPrefix (fun i => t i ≤ n)).mpr
      ⟨fun i live rd => Nat.le_trans (rf i rd) live,
       fun i j e live => Nat.le_trans (old i j e) live,
       fun i j e live => Nat.le_trans (added i j e) live⟩

theorem commute (s : g.E → Prop) (h : Past r.x s) :
    (execution r.x s).cause =
      Hull (execution g.x s).cause (Hull.Within s r.edge) ∧
    (∀ i j, (program r.stamp.program s).programOrder i j ↔
      (program g.p s).programOrder i j ∨ Hull.Within s r.edge i j) := by
  constructor
  · funext i j
    exact propext (Hull.within s h)
  · intro i j
    constructor
    · rintro ⟨a,b,(po|edge)⟩
      · exact .inl ⟨a,b,po⟩
      · exact .inr ⟨a,b,edge⟩
    · rintro (⟨a,b,po⟩|⟨a,b,edge⟩)
      · exact ⟨a,b,.inl po⟩
      · exact ⟨a,b,.inr edge⟩

#assert_proof_axioms Hull.least
#assert_proof_axioms Hull.within
#assert_proof_axioms upper
#assert_proof_axioms sameLocation
#assert_proof_axioms valid
#assert_proof_axioms stamp
#assert_proof_axioms least
#assert_proof_axioms past_iff
#assert_proof_axioms exactPrefix
#assert_proof_axioms unchangedProgram
#assert_proof_axioms timed
#assert_proof_axioms commute
#print axioms exactPrefix
#print axioms timed
#print axioms commute
end Trim
end Q1.Progress.Output.Dispatch.W2PO
