import EVSourceBracket
import EVSourcePacket

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceClient
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

open Independent (good fits)
open SourceOrder SourceCells SourceVisit
local notation "shared0" => Independent.payload
local notation "p0" => Posting.now good

/-- A concrete accepted run at the independent fixture has real, selected
    checks on both sides of a wrap. Dropping causes to the minimum leaves
    all RF, values, coherence and cut consistency intact. It loses a
    prescribed ingress, and cannot be another recorded run on this input. -/
theorem selectedGap :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      Strength z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, Join.Recorded z p0 H Y ∧
      ∃ a b, Repetition z p0 H Y a b ∧
        Actions z p0 H Y a ∧ Packet z p0 H Y a ∧
        Actions z p0 H Y b ∧ Packet z p0 H Y b ∧
        let Z := leanest z p0 H Y
        Eligible z p0 H Y Z ∧ ¬ Join.Recorded z p0 H Z ∧
        (∀ k, a.clock.copy < k → ¬ NativeAt z p0 H k) ∧
        (∀ k, b.clock.copy < k → ¬ NativeAt z p0 H k) ∧
        ∃ i j, Y.cause i j ∧ ¬ Z.cause i j := by
  obtain ⟨m,h,first,strong,accepted,answer,H,Y,g,a,b,again,_⟩ := recordedClient
  have fixed0 := strong.fixed
  obtain ⟨ok,j,_,lost⟩ := gap shared0 fits h first.1 g a
  have missing := lost 0 .mask
  refine ⟨m,h,first,strong,accepted,answer,H,Y,g,a,b,again,
    actions fixed0 g a,SourceVisit.packet g a,actions fixed0 g b,SourceVisit.packet g b,ok,?_,
    SourceCells.gapAt shared0 fits h first.1 g a,SourceCells.gapAt shared0 fits h first.1 g b,_,_,missing⟩
  intro other
  exact missing.2 ((other.actual.physical _ _).mpr ((g.actual.physical _ _).mp missing.1))

#assert_proof_axioms selectedGap
#print axioms selectedGap
end SourceClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
