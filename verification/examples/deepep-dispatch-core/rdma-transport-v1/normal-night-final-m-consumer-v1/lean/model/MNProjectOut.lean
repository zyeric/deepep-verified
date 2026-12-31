import MNPrefix
import MNPlane

/-! A cut-dependent frame for actual mapped output addresses in a program
with additional signal addresses. Cells outside the current output are
allowed to have initialization writes. No new hardware address is assumed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 7600000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {d : D} {r : R} {f : F}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
variable {model : Supplied u fit h done}
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "ev0" => Carrier model q ⊕ Pulse.Node
local notation "cal0" => WireBridge.slice model q
variable {H : Checks q → (model).source.g.E}
    {Y : Execution (Carrier model q) Nat}
local notation "P0" => WireBridge.code model q H
local notation "Y0" => WireBridge.run model q H Y
local notation "cut0" => maskP P0 (cal0 k)

open EveningC.Fields (regularAt)
variable {J : (Carrier model q ⊕ Pulse.Node) → (Carrier model q ⊕ Pulse.Node) → Prop}
local notation "aug0" => maskP (Receipt.code P0 J) (Receipt.cut cal0 J k)

/-- The current source support, in terms of actually consumed items on
the uncompleted trace. No hypothesis that the trace eventually finishes. -/
def Produced (v : Pair.Trace B) (k : Nat) (d : D) (r : R) (j : Nat) :=
  ∃ e, Actual v d r k e ∧ e.row B d r = j

include H in
theorem projectedOutput (a : Receipt.Event J) :
    regularAt aug0 a (.inl (.inl (((model).source.m d).addr (.output r j f)))) ↔
      ∃ b : Carrier model q, a = .inl (.inl b) ∧ Written model q H k d r j f b := by
  let addr := ((model).source.m d).addr (.output r j f)
  have older := original P0 cal0 k J a (.inl addr)
  have fields := left (WireBridge.base model q H) (Pulse.code t m)
    (WireBridge.publish model q H) (WireBridge.observe model q H)
    (Live model q) (Pulse.live t m) k
  refine older.trans ?_
  constructor
  · rintro ⟨b,rfl,reg⟩
    obtain ⟨c,rfl,wr⟩ := (fields b addr).mp reg
    exact ⟨c,rfl,wr⟩
  rintro ⟨c,rfl,wr⟩
  exact ⟨_,rfl,(fields (.inl c) addr).mpr ⟨_,rfl,wr⟩⟩

theorem written (fixed0 : OnGraph model) (a : Receipt.Event J) :
    regularAt aug0 a (.inl (.inl (((model).source.m d).addr (.output r j f)))) ↔
      ∃ x : Visit t d m, x.row.r = r ∧ number x = j ∧ x.clock.finish < k ∧
        a = .inl (.inl (emitter model q x f)) := by
  refine (projectedOutput u fit h done (model := model) (q := q) (H := H) (k := k)
    (d := d) (r := r) (j := j) (f := f) a).trans ?_
  constructor
  · rintro ⟨b,rfl,wr⟩
    obtain ⟨x,reader,num,seen,rfl⟩ := (written_iff fixed0 H k d r j f b).mp wr
    exact ⟨x,reader,num,seen,rfl⟩
  rintro ⟨x,reader,num,seen,rfl⟩
  exact ⟨_,rfl,(written_iff fixed0 H k d r j f _).mpr ⟨x,reader,num,seen,rfl⟩⟩

theorem uniqueWrite (fixed0 : OnGraph model) {a b : Receipt.Event J}
    (wa : regularAt aug0 a (.inl (.inl (((model).source.m d).addr (.output r j f))))) (wb : regularAt aug0 b (.inl (.inl (((model).source.m d).addr (.output r j f))))) : a = b := by
  obtain ⟨x,xr,xj,_,rfl⟩ := (written u fit h done fixed0 a).mp wa
  obtain ⟨y,yr,yj,_,rfl⟩ := (written u fit h done fixed0 b).mp wb
  have eq := sameVisit x y (xr.trans yr.symm) (.inr (xj.trans yj.symm))
  subst y
  rfl

#assert_proof_axioms projectedOutput
#assert_proof_axioms written
#assert_proof_axioms uniqueWrite
#print axioms uniqueWrite
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
