import AMGateClass
import AMPackOrder

/-! The strict tests at a landing or a copy are facts of the actual
inner device graph. The coarse clock alone would not distinguish
the tied store and load phases at a copy. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F Use)
open _root_.W2.Stream (Posting Issue Event)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (a : Visit v d n) (b : Visit v d' n)
local notation "model0" => W2.Rise.model u fit h done
local notation "mappedA" => EveningC.Reference.mapping v d n
local notation "mappedB" => EveningC.Reference.mapping v d' n
local notation "tm" => EveningC.Reference.time h.cold
local notation "clk" => EveningC.Reference.clock h.cold

theorem loadBeforeLand (f g : F)
    (edge : ((model0).source).g.x.cause ((((model0).source).m d).read a.row (.rdma f))
      ((((model0).source).m d').writer b.row (.rdma g))) :
    a.clock.copy < b.clock.land := by
  have old := (cellCause_iff u fit h done ((mappedA).read a.row (.rdma f))
    ((mappedB).writer b.row (.rdma g))).mp edge
  change EveningC.SerialCut.lt (tm ((mappedA).read a.row (.rdma f)))
    (tm ((mappedB).writer b.row (.rdma g))) at old
  rw [EveningC.Reference.writeTime] at old
  change EveningC.SerialCut.lt (2*(clk a.row).copy,0) (2*(clk b.row).land,0) at old
  rw [EveningC.Reference.ofLine (cold := h.cold) a.line,
    EveningC.Reference.ofLine (cold := h.cold) b.line] at old
  unfold EveningC.SerialCut.lt at old
  omega

theorem slotBeforeLand (f : Use) (g : F)
    (edge : ((model0).source).g.x.cause ((((model0).source).m d).writer a.row (.slot f))
      ((((model0).source).m d').writer b.row (.rdma g))) :
    a.clock.copy < b.clock.land := by
  have old := (cellCause_iff u fit h done ((mappedA).writer a.row (.slot f))
    ((mappedB).writer b.row (.rdma g))).mp edge
  change EveningC.SerialCut.lt (tm ((mappedA).writer a.row (.slot f)))
    (tm ((mappedB).writer b.row (.rdma g))) at old
  rw [EveningC.Reference.writeTime,EveningC.Reference.writeTime] at old
  change EveningC.SerialCut.lt (2*(clk a.row).copy,5) (2*(clk b.row).land,0) at old
  rw [EveningC.Reference.ofLine (cold := h.cold) a.line,
    EveningC.Reference.ofLine (cold := h.cold) b.line] at old
  unfold EveningC.SerialCut.lt at old
  omega

theorem slotBeforePull (f : Use) (g : F)
    (edge : ((model0).source).g.x.cause ((((model0).source).m d).writer a.row (.slot f))
      (((model0).source).read d' b.row g)) :
    a.clock.copy < b.clock.copy := by
  have old := (cellCause_iff u fit h done ((mappedA).writer a.row (.slot f))
    (.pull d' b.row g)).mp edge
  change EveningC.SerialCut.lt (tm ((mappedA).writer a.row (.slot f)))
    (tm (.pull d' b.row g)) at old
  rw [EveningC.Reference.writeTime] at old
  change EveningC.SerialCut.lt (2*(clk a.row).copy,5) (2*(clk b.row).copy,4) at old
  rw [EveningC.Reference.ofLine (cold := h.cold) a.line,
    EveningC.Reference.ofLine (cold := h.cold) b.line] at old
  unfold EveningC.SerialCut.lt at old
  omega

theorem afterBeforeLand {e : ((model0).source).g.E} (early : AfterLoad (model0).source a e) (g : F)
    (edge : ((model0).source).g.x.cause e ((((model0).source).m d').writer b.row (.rdma g))) :
    a.clock.copy < b.clock.land := by
  obtain ⟨f,rfl|before⟩ := early
  · exact loadBeforeLand u fit h done a b f g edge
  exact loadBeforeLand u fit h done a b f g (((model0).source).g.ok.causeTrans before edge)

theorem slotBeforeCopy {e : ((model0).source).g.E} (f : Use) (late : BeforePut (model0).source b e)
    (edge : ((model0).source).g.x.cause ((((model0).source).m d).writer a.row (.slot f)) e) :
    a.clock.copy < b.clock.copy := by
  obtain ⟨g,rfl|after⟩ := late
  · exact slotBeforePull u fit h done a b f g edge
  exact slotBeforePull u fit h done a b f g (((model0).source).g.ok.causeTrans edge after)

#assert_proof_axioms loadBeforeLand
#assert_proof_axioms slotBeforeLand
#assert_proof_axioms slotBeforePull
#assert_proof_axioms afterBeforeLand
#assert_proof_axioms slotBeforeCopy
#print axioms slotBeforeCopy
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
