import AMGapSource
import AMInventory

/-! Completion ensures that every active store is the source of
some selected read. A peer store can have other, unused replicas.
Select a use of its field, without requiring all replicas to be used. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Ended load pull deposit take stage fetch)
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) {m : Nat}
    {R : Event p → Event p → Prop} {i j : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "keys" => DataEdge u cold p

theorem traceGap_iff :
    FirstGap sch (Used p) i j ↔ NextWriter sch i j ∧ ¬ HasEarlier sch i ∧
      Supplies sch (fun r => (sch).access r = .read) i ∧ ¬ Supplies sch (Used p) i :=
  gapSource_iff (_root_.W2.Stream.spans u.bytes cold p) (fun _ h => usedRead u cold p h)

theorem peerSupplies (e : Ended v) (f : F) :
    Supplies sch (Used p) (deposit p (p.done e) f) := by
  obtain ⟨t,hit,eq⟩ := (support f f).mp (.inl rfl)
  exact ⟨take p e t,.peer e t f hit,congrArg (deposit p (p.done e)) eq⟩

theorem portSupplies (a : Channel.Port v m) : Supplies sch (Used p) (a.wr p) := by
  obtain ⟨d,x,t|f⟩ := a
  · cases t with
    | rdma g => exact ⟨load p x.issue g,.input x.endAt g,rfl⟩
    | slot z => exact peerSupplies u cold p x.endAt z.field
    | tile w => exact ⟨stage p x.endAt w,.tile x.endAt w,rfl⟩
    | output g => exact ⟨fetch p x.endAt g,.result x.endAt g,rfl⟩
  exact ⟨pull p x.issue f,.buffer x.endAt f,rfl⟩

theorem finishedSupplies (done : v.Finished m) (wr : (sch).access i = .write) :
    Supplies sch (Used p) i := by
  obtain ⟨a,rfl⟩ := (Channel.stores cold done p u i).mp wr
  exact portSupplies u cold p a

theorem finishedNoGap (done : v.Finished m) :
    ∀ i j, ¬ FirstGap sch (Used p) i j := by
  intro x y g
  exact ((traceGap_iff u cold p).mp g).2.2.2 (finishedSupplies u cold p done g.pair.first)

theorem finishedData (done : v.Finished m) :
    DataResults u cold p keys :=
  (intersection_iff u cold p).mpr (finishedNoGap u cold p done)

theorem finishedData_iff (done : v.Finished m) (sub : ∀ i j, R i j → flow u cold p i j) :
    DataResults u cold p R ↔ ∀ i j, keys i j → R i j := by
  rw [cover_iff u cold p sub]
  exact ⟨And.left,fun h => ⟨h,fun a b g => (finishedNoGap u cold p done a b g).elim⟩⟩

theorem finishedMinimal_iff (done : v.Finished m) :
    InclusionMinimal u cold p R ↔ R = keys := by
  constructor
  · rintro ⟨sub,ok,small⟩
    have need := (finishedData_iff u cold p done sub).mp ok
    have rev := small _ need (finishedData u cold p done)
    funext a b
    exact propext ⟨rev a b,need a b⟩
  intro eq
  subst R
  refine ⟨dataSub u cold p,finishedData u cold p done,?_⟩
  exact fun T inc ok => (finishedData_iff u cold p done (R := T)
    (fun a b h => dataSub u cold p a b (inc a b h))).mp ok

#assert_proof_axioms traceGap_iff
#assert_proof_axioms peerSupplies
#assert_proof_axioms portSupplies
#assert_proof_axioms finishedSupplies
#assert_proof_axioms finishedNoGap
#assert_proof_axioms finishedData
#assert_proof_axioms finishedData_iff
#assert_proof_axioms finishedMinimal_iff
#print axioms finishedNoGap
#print axioms finishedMinimal_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
