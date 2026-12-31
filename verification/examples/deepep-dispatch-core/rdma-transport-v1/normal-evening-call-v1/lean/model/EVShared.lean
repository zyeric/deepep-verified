import EVOverlap

/-! Fix a single z, posting a, writer function H and joined execution Y
before any other trace, retained prefix, logical posting or model query.
For an actual completed trace no renewal of the original posting is needed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q a : Posting w}
    {H : Checks a → z.source.g.E} {Y : Execution (Carrier z a) Nat}
    {X : Execution (Event p) Nat} {T : Execution (Event q) Nat}
    {i j : Event p} {e f : Carrier z a}

local notation "src0" => _root_.W2.Stream.trace u.bytes cold p
local notation "dst0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "graph0" => added z a (Join.guarded u h.cold a m) H
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

structure Shared (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat) : Prop where
  strength : Strength z
  recorded : Join.Recorded z a H Y
  determined : ∀ J Z, BasisGraph z a J Z → H = J ∧ Y = Z
  outputs : Late.OutputAt z ∧ (∀ d r, Output.Result w d r m)
  exact : ∀ k, m ≤ k → Visible z k = specification u ∧
    Cell (Join.witness z a) k = specification u ∧ Online.packed w k = (m,.accepted)
  original : ∀ k, ∀ q : Posting w, Cross.Due q k ∧ Coupled z a H Y k h.cold q q
  across : ∀ v : Pair.Trace B, ∀ k, ∀ same : Viability.PairedSame v w k,
    ∀ cold : v.state 0 = Pair.initial B, Cross.Along z same cold ∧
      ∀ p : Posting v,
        (Cross.Due p k ↔ ∃ q : Posting w,
          Cross.Transfers z same cold p q ∧ Coupled z a H Y k cold p q) ∧
        (∀ q, Coupled z a H Y k cold p q ↔ Cross.Keeps same p q) ∧
        (∀ q, ∀ X : Execution (Event p) Nat, ∀ T : Execution (Event q) Nat,
          Linked z a H Y k cold X T ↔ GraphLift z k cold X T)

theorem share (strong : Strength z) (g : Join.Recorded z a H Y) : Shared z a H Y := by
  have fixed0 := strong.fixed
  have endpoint0 := fixed0.base.endpoint
  refine ⟨strong,g,fun _ _ other => only g.toBasisGraph other,
    ⟨Late.output _,Output.terminal h.cold done⟩,?_,?_,?_⟩
  · intro k le
    have terminal := g.run.terminal k le
    exact ⟨endpoint0.exact k le,terminal.1,terminal.2.1⟩
  · intro k q
    have same : Viability.PairedSame w w k := ⟨rfl,fun _ _ => rfl⟩
    have coupled := own fixed0 g k q
    exact ⟨(Cross.due_iff same h.cold done q).mpr
      ⟨q,(coupled_iff fixed0 g same h.cold q q).mp coupled⟩,coupled⟩
  intro v k same cold
  refine ⟨Cross.along endpoint0 same cold,fun p => ?_⟩
  exact ⟨transfer_iff fixed0 g same cold p,coupled_iff fixed0 g same cold p,
    fun _ _ _ => ⟨Linked.toGraphLift,link g⟩⟩

/-- The common witness has no extra hidden existence condition beyond
Strength and the existing least-graph contract. -/
theorem shared_iff (strong : Strength z) :
    Shared z a H Y ↔ BasisGraph z a H Y :=
  ⟨fun s => s.recorded.toBasisGraph,fun b => share strong (Join.recorded strong.fixed b)⟩

theorem pickShared (strong : Strength z) (a : Posting w) :
    ∃ H Y, Shared z a H Y ∧ ∀ J Z, Shared z a J Z → H = J ∧ Y = Z := by
  obtain ⟨H,Y,b⟩ := strong.allGraphs a
  have s := (shared_iff strong).mpr b
  exact ⟨H,Y,s,fun _ _ other => s.determined _ _ other.recorded.toBasisGraph⟩

#assert_proof_axioms share
#assert_proof_axioms shared_iff
#assert_proof_axioms pickShared
#print axioms pickShared
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
