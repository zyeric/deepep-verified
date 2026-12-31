import AMInspectEndPeer

/-! Even for a skipped reader, identify the reservation and landing
of its source. All older same-slot checks are present before this
reservation. The posting clock does not affect these endpoints. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open EveningC (Read)
open Native.Joint (Token Readout)
variable {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
local notation "G" => added z p rel F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
open EveningC.Reuse (Reserved)
open EveningC.Reuse.Projection (AtRead Op)
variable {x : Checks p} {t send land close report pack : Nat}

structure InspectionWindow (z : Supplied u fit h done) (p : Posting v)
    (X : Execution (Event p) Nat) (F : Checks p → z.source.g.E)
    (x : Checks p) (d c : D) (s : S) (j t pack land i : Nat) : Prop where
  reserved : Reserved v d n c s j t pack
  ordered : pack < land ∧ land < i ∧ i < n
  previous : ∀ r' j' (y : Checks p), CheckKey y d c s r' j' → j' < j → j'%4 = j%4 →
    Live z p pack (.inr y)
  logical : ∀ tick k, byCut (raw u.bytes h.cold p tick) k (X.readsFrom x.val) ↔ pack < k
  physical : ∀ k, Live z p k (.inl (F x)) ↔ land < k
  inspected : ∀ k, Live z p k (.inr x) ↔ i < k

theorem maskTransit (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckRecord z p rel X F Y x d c s r j t send land i close report) :
    ∃ pack, InspectionWindow z p X F x d c s j t pack land i := by
  obtain ⟨r',a,peer⟩ := selectedPeer good fixed0 binds run left
  obtain ⟨_,_,right⟩ := peer.row
  have act : Access (v.channel c) d s r' j .metadata a.clock.inspect := .inspect right.logged
  have id := (identifiedProbe p act a).mpr right.named
  have controls := controlsOfVisit right.token right.actual id
  have res := a.reserved
  rw [id.channel,id.sender,id.absolute,controls.token] at res
  have src : X.readsFrom x.val = a.writeAt p (.rdma .mask) := by
    rw [left.origin]
    change _ = Sum.inl (d,Op.put a.row.item.point.channel a.row.item.source a.row.item.ticket .mask)
    rw [id.channel,id.sender,id.absolute]
  have start : a.clock.pack < land := by
    rw [← controls.delivery]
    have ord := a.line.ordered
    omega
  refine ⟨a.clock.pack,res,⟨start,left.actual.path.clocks.2.1,
    metadataBeforeEnd done (.inspect left.logged)⟩,?_,?_,?_,?_⟩
  · rintro r0 j0 y ⟨b,old,name⟩ lt slot
    have check0 : AtRead v d n c s r0 j0 .metadata b .mask :=
      ⟨old,metadataBeforeEnd done old,.inr ⟨rfl,rfl⟩⟩
    apply (checked Issue.start y a.clock.pack).mpr
    rw [name]
    exact (checkTime (p := p) u h.cold Issue.start old a.clock.pack).mpr
      (EveningC.Reuse.Projection.before h.cold check0 res lt slot)
  · intro tick k
    rw [src]
    exact (logicalGates a u h.cold p tick (.rdma .mask) k).2
  · intro k
    rw [peer.writer,← controls.delivery]
    exact nodeGate fixed0 p a (.landing .mask) k
  intro k
  exact (retained_iff (good.restriction k) left.joined).symm.trans (left.cuts k)

theorem InspectionWindow.interval (w : InspectionWindow z p X F x d c s j t pack land i)
    (tick : Issue v → Nat) (k : Nat) :
    byCut (raw u.bytes h.cold p tick) k (X.readsFrom x.val) ∧
      ¬ Live z p k (.inl (F x)) ↔ pack < k ∧ k ≤ land := by
  rw [w.logical tick k,w.physical k]
  omega

theorem InspectionWindow.nonempty (w : InspectionWindow z p X F x d c s j t pack land i)
    (tick : Issue v → Nat) :
    byCut (raw u.bytes h.cold p tick) (pack+1) (X.readsFrom x.val) ∧
      ¬ Live z p (pack+1) (.inl (F x)) ∧ ¬ Live z p (pack+1) (.inr x) := by
  have ord := w.ordered
  rw [w.logical tick,w.physical,w.inspected]
  omega

#assert_proof_axioms maskTransit
#assert_proof_axioms InspectionWindow.interval
#assert_proof_axioms InspectionWindow.nonempty
#print axioms maskTransit
#print axioms InspectionWindow.interval
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
