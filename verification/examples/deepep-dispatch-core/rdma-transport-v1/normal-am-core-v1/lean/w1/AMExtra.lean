import AMOnGraph
import AMCrossRead

/-! A sharper limit for the actual event map. The provider synchronizes
a whole buffer before its first pull. Field dependencies alone do not
impose that fence. A reverse logical edge can survive every maximal
clock and still violate one-way cause transport at a concrete cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Event Posting Issue byCut load pull)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    {z : Supplied u fit h done} (a : Visit v d n)

theorem bufferFence (s : Source v n u) (f g : F) :
    s.g.x.cause ((s.m d).read a.row (.rdma f)) (s.read d a.row g) := by
  have batch := (s.provider d).flight
  exact s.g.ok.causeTrans ((batch.inbound a.row f).cause s.g.ok)
    (s.g.ok.causeTrans ((batch.arrived a.row f).cause s.g.ok)
      (s.g.ok.causeTrans ((batch.issued a.row).cause s.g.ok) ((batch.reads a.row g).cause s.g.ok)))

def Carries (z : Supplied u fit h done) (p : Posting v)
    (X : Execution (Event p) Nat) (tick : Issue v → Nat) (k : Nat) :=
  let A := byCut (raw u.bytes h.cold p tick) k
  let C := W2.Full.prefixAt z k
  ∀ i j e f, Image p z.source i e → Image p z.source j f →
    C e → C f → (maskX X A).cause i j → (maskX z.source.g.x C).cause e f

def FenceGap (z : Supplied u fit h done) (p : Posting v) (a : Visit v d n) :=
  let T := twoFields u h.cold p
  let X := least (_root_.W2.Stream.trace u.bytes h.cold p) T
  let Y := gapReverse u h.cold p a.issue 7 8
  let l := (z.source.m d).read a.row (.rdma (.x 7))
  let r := z.source.read d a.row (.x 8)
  ReadGap u h.cold p a.issue 7 8 ∧ Running z p T X ∧ Running z p T Y ∧
  Cell X = Cell Y ∧ a.issue.start < n ∧
  ∀ tick k, a.issue.start < k →
    (maskX z.source.g.x (W2.Full.prefixAt z k)).cause l r ∧
    ¬ Carries z p Y tick k ∧
    (MaxWindow u h.cold p tick →
      MatchedCut z p tick T X k ∧ MatchedCut z p tick T Y k)

theorem fenceGap (fixed0 : OnGraph z) (p : Posting v) : FenceGap z p a := by
  have pair := cross78 u h.cold p a.issue
  have g : Builds u h.cold p (twoFields u h.cold p) := (maxWorksF u h.cold p).1
  have x := running fixed0 g pair.first
  have y := running fixed0 g pair.second
  have strict : a.issue.start < n := by
    have ord := a.line.ordered
    have fin := a.line.ended
    rw [a.started]
    omega
  refine ⟨pair,x,y,x.table.trans y.table.symm,strict,?_⟩
  intro tick k early
  let l : Port v n := ⟨d,a,.data (.rdma (.x 7))⟩
  let r : Port v n := ⟨d,a,.work (.x 8)⟩
  have gate (b : Port v n) (time : b.readTick = a.clock.copy) (open0 : b.ready k) :
      W2.Full.prefixAt z k (b.read z.source) := by
    have api := b.gates z p tick fixed0.base.endpoint fixed0.host k
    exact api.sample.mpr ⟨api.readAt.mpr (time.symm ▸ (a.started ▸ early : a.clock.copy < k)),open0⟩
  have left := gate l rfl (by intro _ eq; cases eq)
  have right := gate r rfl (by intro _ eq; cases eq)
  have forward := bufferFence a z.source (.x 7) (.x 8)
  refine ⟨⟨left,right,forward⟩,?_,?_⟩
  · intro lifts
    have bad := lifts _ _ _ _ (.rd r) (.rd l) right left ((pair.cut tick k).mpr early)
    exact z.source.g.ok.causeIrrefl _ (z.source.g.ok.causeTrans forward bad.2.2)
  intro win
  have le := (maxRead u h.cold p win).upper
  exact ⟨(x.allCuts tick).mpr le k,(y.allCuts tick).mpr le k⟩

#assert_proof_axioms bufferFence
#assert_proof_axioms fenceGap
#print axioms fenceGap
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
