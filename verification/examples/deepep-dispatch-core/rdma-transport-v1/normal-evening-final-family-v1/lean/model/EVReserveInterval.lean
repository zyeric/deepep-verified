import EVRefund

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open WireBridge
open Extra.Fifo (Cross)
open WireLog
set_option maxRecDepth 65536
set_option maxHeartbeats 670000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable {c : D} {q cut land send close report pack issue applyAt read request amount : Nat}
    {x y : Checks p}
local notation "rule" => Join.guarded u h.cold p m
local notation "orig" => Join.witness z p
local notation "mx0" => _root_.W2.Mask.execution
local notation "mp0" => _root_.W2.Mask.program

structure Protection (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q cut : Nat) : Prop where
  boundary : ReturnAt v m c d s q cut
  issued : cut < m → ∃ j, Refund z p H Y d c s q cut j
  through : ∀ r, ∃ x : Checks p, (∀ y, CheckKey y d c s r q → y = x) ∧
    ∃ t send land i close report pack,
      CheckRecord z p (Join.guarded u h.cold p m) (Join.witness z p) H Y x d c s r q t send land i close report ∧
      InspectionWindow z p (Join.witness z p) H x d c s q t pack land i ∧
      CheckWire z p H x d c s r send land report ∧ report < cut ∧
      ∀ k, k ≤ m →
        ((cutAt v k).RdmaUnreclaimed c d s q ↔ land < k ∧ k ≤ cut) ∧
        ((cutAt v k).RdmaUnreclaimed c d s q ↔ Live z p k (.inl (H x)) ∧
          ¬ Pulse.covers v m k c (.credit d s) q)
  tail : (cutAt v m).RdmaUnreclaimed c d s q ↔ cut = m
  left : cut = m → (B.slice c).total d s ≤ q + 4
  settled : (cutAt v m).data c d s = [] ∧ (cutAt v m).grants c d s = [] ∧
    (cutAt v m).holder c d s = none

theorem protection (fixed0 : OnGraph z) (g : Recorded z p H Y) (high : q < (B.slice c).total d s)
    (when0 : ReturnAt v m c d s q cut) : Protection z p H Y d c s q cut := by
  have end0 := done.complete c
  have finished : appliedPrefix v c d s m ≤ q ↔ (cutAt v m).RdmaUnreclaimed c d s q :=
    ⟨fun le => ⟨le,Nat.lt_of_lt_of_eq high (end0.links d s).2.2.1.symm⟩,fun pair => pair.1⟩
  have act := refund fixed0 g when0
  refine ⟨when0,act,?_,(when0.residual.trans finished).symm,
    fun eq => Nat.le_trans (end0.links d s).2.2.2.2 (Nat.add_le_add_right (when0.residual.mp eq) _),
    wire_drained v m c d s end0⟩
  intro lane
  obtain ⟨a,only,tok,e,l,j,finish0,rep,target⟩ :=
    byReader g.actual fixed0 g.binds g.run high lane
  obtain ⟨pk,win⟩ := maskTransit g.actual fixed0 g.binds g.run target
  have prior : rep < cut := by
    rcases Nat.lt_or_eq_of_le when0.endBound with lt|eq
    · obtain ⟨scan,paid⟩ := act lt
      exact Nat.lt_trans (paid.all lane a _ _ _ _ _ _ target).1 paid.steps.1
    exact eq.symm ▸ target.actual.path.clocks.2.2.2.2
  refine ⟨a,only,tok,e,l,j,finish0,rep,pk,target,win,checkWireOfRecord fixed0 g target,prior,?_⟩
  intro k le
  have link : (cutAt v k).RdmaUnreclaimed c d s q ↔ Live z p k (.inl (H a)) ∧
      ¬ Pulse.covers v m k c (.credit d s) q := WireBridge.protectedAt target win le
  exact ⟨link.trans (and_congr (win.physical k)
    ((not_congr (when0.exact k le)).trans Nat.not_lt)),link⟩

theorem everyTicket (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (high : q < (B.slice c).total d s) :
    ∃ j, Protection z p H Y d c s q j ∧ ∀ l, Protection z p H Y d c s q l → l = j := by
  obtain ⟨j,b⟩ := returnAt h.cold m c d s q
  exact ⟨j,protection fixed0 g high b,fun _ x => returnOnly x.boundary b⟩

#assert_proof_axioms protection
#assert_proof_axioms everyTicket
#print axioms everyTicket
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
