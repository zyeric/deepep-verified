import EVWireData
import EVWireCheck
import EVWirePay
import EVWirePort
import EVWireCut
import EVPulseStatus

/-! A check on this execution uses exactly its recorded mask. The
actual submit reads ready, delivery publishes the mask, and reporting
follows the check. These times are not conflated with logical posting. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open EveningC (Read)
open Pulse (Node Reads)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "prog" => code z p H
local notation "exec0" => run z p H Y
local notation "atK" => slice z p

/-- Candidate RF writers range over both summands. No same-value or
cross-address substitution can stand in for the sampled version. -/
theorem wordExactAt {r : Node} (hit : Reads v n r)
    (k : Nat) (writer : Carrier z p ⊕ Node) (val : Nat) :
    Read (maskP prog (atK k)) (maskX exec0 (atK k)) (.inr r) writer val ↔
      writer = .inr (Pulse.source v r) ∧ val = Pulse.number v r ∧ Pulse.clock r ≤ k := by
  constructor
  · intro x
    have seen : Pulse.live v n k r := x.earlier.2.1
    exact ⟨x.source.symm,x.loaded.symm,seen.1⟩
  rintro ⟨rfl,rfl,le⟩
  exact rawReadAt_iff.mpr ⟨le,hit,rfl,rfl⟩

def Inspections (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) : Prop :=
  ∀ x, ∃ d c s l j t send land i close report pack version,
    CheckRecord z p (Join.guarded u h.cold p n) (Join.witness z p) H Y x d c s l j t send land i close report ∧
    InspectionWindow z p (Join.witness z p) H x d c s j t pack land i ∧
    CheckWire z p H x d c s l send land report ∧ ReadyOrigin v n c d s send version ∧
    ∀ k writer val, let P := maskP (code z p H) (slice z p k)
                    let X := maskX (run z p H Y) (slice z p k)
      (Read P X (.inl (.inr x)) writer val ↔ writer = .inl (.inl (H x)) ∧
        val = (B.mask s d ((B.slice c).first s+t)).val ∧ i < k) ∧
      (Read P X (.inr (.get c (.ready d s) send 0)) writer val ↔
        writer = .inr (.put c (.ready d s) version) ∧
        val = (v.channel c).values send (.ready d s) 0 ∧ send < k)

theorem inspections (fixed0 : OnGraph z) (g : Recorded z p H Y) : Inspections z p H Y := by
  intro x
  obtain ⟨d,c,s,l,j,t,send,land,i,close,report,pack,row,window,_,_,check⟩ := dataCheck g x
  have wire := checkWireOfRecord fixed0 g row
  obtain ⟨version,origin⟩ := wire.ready
  refine ⟨d,c,s,l,j,t,send,land,i,close,report,pack,version,row,window,wire,origin,?_⟩
  intro k writer val P X
  refine ⟨check k writer val,?_⟩
  have eq := wordExactAt (H := H) (Y := Y) wire.submitted.1 k writer val
  rw [origin.source] at eq
  exact eq

theorem wordStep {c : D} {word : Word} {i : Nat} {lane : L} {x : Nat} :
    (maskP prog (atK k)).access (.inr (.get c word i lane)) = .read ∧
      (maskX exec0 (atK k)).readValue (.inr (.get c word i lane)) = x ↔
      i < k ∧ i < n ∧ (v.offer i).channel = c ∧ (WireLog.stepView v i).read B lane = some (word,x) := by
  rw [_root_.W2.Mask.rd,← Pulse.stepRead]
  change (Pulse.live v n k (.get c word i lane) ∧
    (Pulse.code v n).access (.get c word i lane) = .read) ∧ _ ↔ _
  exact ⟨fun a => ⟨a.1.1.1,a.1.2,a.2⟩,
    fun a => ⟨⟨⟨a.1,.inr (Pulse.rd.mp a.2.1)⟩,a.2.1⟩,a.2.2⟩⟩

#assert_proof_axioms wordExactAt
#assert_proof_axioms inspections
#assert_proof_axioms wordStep
#print axioms inspections
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
