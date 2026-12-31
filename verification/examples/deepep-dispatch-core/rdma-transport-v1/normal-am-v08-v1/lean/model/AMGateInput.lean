import AMGateBasis
import AMPackOrder

/-! Three kinds of actual data access suffice to test the nonterminal
inequalities. Each one carries its field. Physical ordering uses the
microposition, logical ordering uses just the natural tick. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F Use)
open _root_.W2.Stream (Event Issue Posting)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (p : Posting v)
    (a : Visit v d n) (b : Visit v d' n)
local notation "model0" => W2.Rise.model u fit h done

inductive Inlet
  | landing (f : F)
  | copy (f : F)
  | posting (op : Use)

namespace Inlet

def event : Inlet → Event p
  | .landing f => a.writeAt p (.rdma f)
  | .copy f => a.readAt p (.rdma f)
  | .posting op => a.writeAt p (.slot op)

noncomputable def cell : Inlet → EveningC.Reference.Event v n
  | .landing f => (EveningC.Reference.mapping v d n).writer a.row (.rdma f)
  | .copy f => (EveningC.Reference.mapping v d n).read a.row (.rdma f)
  | .posting op => (EveningC.Reference.mapping v d n).writer a.row (.slot op)

def physical : Inlet → Nat × Nat
  | .landing _ => (2*a.clock.land,0)
  | .copy _ => (2*a.clock.copy,0)
  | .posting _ => (2*a.clock.copy,5)

def logical (t : Issue v → Nat) : Inlet → Nat
  | .landing _ => a.clock.pack
  | .copy _ => a.clock.copy
  | .posting _ => t a.issue

theorem mapped (x : Inlet) : Image p (model0).source (event p a x) ⟨true,cell a x⟩ := by
  cases x with
  | landing f => exact .wr ⟨d,a,.data (.rdma f)⟩
  | copy f => exact .rd ⟨d,a,.data (.rdma f)⟩
  | posting op => exact .wr ⟨d,a,.data (.slot op)⟩

theorem physicalTime (cold : v.state 0 = Pair.initial B) (x : Inlet) :
    EveningC.Reference.time cold (cell a x) = physical a x := by
  cases x with
  | copy f =>
    change (2*(EveningC.Reference.clock cold a.row).copy,0) = (2*a.clock.copy,0)
    rw [EveningC.Reference.ofLine (cold := cold) a.line]
  | landing _ | posting _ =>
    simp only [cell,physical,EveningC.Reference.writeTime,EveningC.Reference.start,
      EveningC.Reference.ofLine (cold := cold) a.line]

theorem logicalTime (cold : v.state 0 = Pair.initial B) (t : Issue v → Nat) (x : Inlet) :
    stamp (raw u.bytes cold p t) (event p a x) = logical a t x := by
  cases x with
  | landing f => exact (logicalClock a u cold p t (.rdma f)).2
  | copy f => exact (logicalClock a u cold p t (.rdma f)).1
  | posting op => exact (logicalClock a u cold p t (.slot op)).2

theorem sends_iff (x y : Inlet) :
    Sends p (model0).source (event p a x) (event p b y) ↔
      EveningC.SerialCut.lt (physical a x) (physical b y) := by
  have left := mapped u fit h done p a x
  have right := mapped u fit h done p b y
  have fx := canonicalFixed u fit h done p
  have pair := cellCause_iff u fit h done (cell a x) (cell b y)
  change _ ↔ EveningC.SerialCut.lt (EveningC.Reference.time h.cold (cell a x))
    (EveningC.Reference.time h.cold (cell b y)) at pair
  rw [physicalTime a h.cold x,physicalTime b h.cold y] at pair
  constructor
  · rintro ⟨i,j,l,r,edge⟩
    have ai := (fx.exactPair _ _ _ _ l left).mp rfl
    have bj := (fx.exactPair _ _ _ _ r right).mp rfl
    rw [ai,bj] at edge
    exact pair.mp edge
  intro lt
  exact ⟨_,_,left,right,pair.mpr lt⟩

end Inlet

def InputOrder (t : Issue v → Nat) :=
  ∀ {d d' : D} (a : Visit v d n) (b : Visit v d' n) (x y : Inlet),
    Sends p (model0).source (Inlet.event p a x) (Inlet.event p b y) →
      stamp (raw u.bytes h.cold p t) (Inlet.event p a x) ≤
        stamp (raw u.bytes h.cold p t) (Inlet.event p b y)

#assert_proof_axioms Inlet.mapped
#assert_proof_axioms Inlet.physicalTime
#assert_proof_axioms Inlet.logicalTime
#assert_proof_axioms Inlet.sends_iff
#print axioms Inlet.sends_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
