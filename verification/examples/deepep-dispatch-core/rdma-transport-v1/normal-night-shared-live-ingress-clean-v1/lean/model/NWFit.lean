import NWStamp

/-! Exact conservativity on old executions that cover all old cuts.
Projection equality is equality of the full execution, including RF and
read values, not only inclusion of the requested cause pairs. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "base0" => Carrier model0 p ⊕ Node
local notation "sub0" => _root_.W2.Mask.execution
local notation "cut0" => _root_.W2.Mask.program

variable {X : Execution Node Nat}
local notation "origin" argH:arg => WireBridge.code model0 p argH
local notation "times" => slice model0 p
local notation "plan0" argH:arg => requests u fit h done p argH X
local notation "strong0" argH:arg => Receipt.code (origin argH) (plan0 argH)
local notation "date0" argH:arg => Receipt.cut times (plan0 argH)
local notation "ref0" argH:arg argY:arg => WireBridge.run model0 p argH argY
local notation "clip" t:arg i:arg => sub0 t (times i)

theorem requests_iff
    {H : Checks p → (model0).source.g.E} {Z : Execution base0 Nat}
    (log : Poll.Tape v n X) :
    Receipt.Bound (plan0 H) Z ↔ ∀ k,
      Enforces u fit h done p H k (Fuse.dataPart (clip Z k)) ∧
      Signals v n k (clip Z k) := by
  constructor
  · intro all i
    constructor
    · intro a b need
      exact ⟨need.1,need.2.1,all _ _ (.inl ⟨a,b,i,rfl,rfl,need⟩)⟩
    intro r rd seen
    have live : Pulse.live v n i r := ⟨seen,.inr rd⟩
    exact ⟨Pulse.atCut h.words i r live (Pulse.rd.mpr rd),live,
      all _ _ (.inr ⟨_,_,rfl,rfl,log.anchor rd⟩)⟩
  rintro each a b (⟨i,j,k,rfl,rfl,need⟩ | ⟨w,r,rfl,rfl,anch⟩)
  · exact ((each k).1 i j need).2.2
  obtain ⟨rd,rfl⟩ := log.anchor_iff.mp anch
  exact ((each (Pulse.clock r)).2 r rd (Nat.le_refl _)).2.2

theorem bound_iff
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {Z : Execution base0 Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) (s : Receipt.Series (origin H) Z times) :
    Receipt.Bound (plan0 H) Z ↔ ∀ k a b, (clip (ref0 H Y) k).cause a b → (clip Z k).cause a b := by
  rw [requests_iff u fit h done log]
  exact forall_congr' fun k => (together u fit h done fixed0 g (s.cuts k)).symm

theorem extension_iff
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) (Z : Execution base0 Nat) :
    (∃ T, Receipt.Series (strong0 H) T (date0 H) ∧ Fuse.dataPart T = Z) ↔
    Receipt.Series (origin H) Z times ∧
      ∀ k a b, (clip (ref0 H Y) k).cause a b → (clip Z k).cause a b := by
  rw [Receipt.series_iff (origin H) Z times (plan0 H)]
  exact ⟨fun ⟨s,h0⟩ => ⟨s,(bound_iff u fit h done fixed0 g log s).mp h0⟩,
    fun ⟨s,h0⟩ => ⟨s,(bound_iff u fit h done fixed0 g log s).mpr h0⟩⟩

theorem concrete
    {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (log : Poll.Tape v n X) :
    Receipt.Series (strong0 H) (Receipt.lift (plan0 H) (ref0 H Y)) (date0 H) ∧
      Fuse.dataPart (Receipt.lift (plan0 H) (ref0 H Y)) = (ref0 H Y) := by
  have can := canonicalExecution fixed0 g
  have s : Receipt.Series (origin H) (ref0 H Y) times := ⟨can.full,can.past,can.cuts⟩
  have bound := (bound_iff u fit h done fixed0 g log s).mpr (fun _ _ _ => id)
  exact ⟨Receipt.expand s bound,Receipt.unchanged _ _⟩

theorem fixedProgram
    {H : Checks p → (model0).source.g.E}
    {X' : Execution Node Nat} (log : Poll.Tape v n X)
    (other : Poll.Tape v n X') :
    (plan0 H) = requests u fit h done p H X' := by
  funext a b
  apply propext
  unfold requests
  apply or_congr Iff.rfl
  apply exists_congr
  intro w
  apply exists_congr
  intro r
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (log.anchor_iff.trans other.anchor_iff.symm))

#assert_proof_axioms requests_iff
#assert_proof_axioms bound_iff
#assert_proof_axioms extension_iff
#assert_proof_axioms concrete
#assert_proof_axioms fixedProgram
#print axioms extension_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
