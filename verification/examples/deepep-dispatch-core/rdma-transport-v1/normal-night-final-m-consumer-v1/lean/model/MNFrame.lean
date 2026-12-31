import MNProjectOut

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

theorem support (fixed0 : OnGraph model) (same : Viability.PairedSame v t n) (le : k ≤ n) :
    (∃ a, regularAt aug0 a (.inl (.inl (((model).source.m d).addr (.output r j f))))) ↔ Produced v k d r j := by
  have cut := Cross.shorter same le
  have start := same.1.trans h.cold
  constructor
  · rintro ⟨a,wa⟩
    obtain ⟨x,rfl,rfl,lt,_⟩ := (written u fit h done fixed0 a).mp wa
    have path := _root_.W2.Stream.Ended.lineAt x.endAt lt
    exact ⟨x.row.item,W2Cut.observedAcross (_root_.W2.Stream.reverse cut) path,rfl⟩
  rintro ⟨e,actual,rfl⟩
  obtain ⟨clock,line⟩ := Output.line start actual
  let row : Direct.Row v d k := ⟨r,e,actual⟩
  let endpoint := _root_.W2.Stream.endedRow row line
  have early := Nat.lt_trans endpoint.after line.ended
  let later := Cross.row cut done endpoint.issue early
  have moved := W2Cut.lineAcross start cut (Nat.le_refl _) line
  have last : clock.finish < m := by
    let end0 := _root_.W2.Stream.endedRow
      (show Direct.Row t d k from ⟨r,e,moved.observed⟩) moved
    exact (end0.byTime m).mpr later.actual
  let visit : Visit t d m := ⟨later,clock,{ moved with observed := later.actual,ended := last }⟩
  exact ⟨_,(written u fit h done fixed0 _).mpr ⟨visit,rfl,rfl,line.ended,rfl⟩⟩

theorem limit (fixed0 : OnGraph model) {a : Receipt.Event J}
    (wr : regularAt aug0 a (.inl (.inl (((model).source.m d).addr (.output r j f))))) : j < hits B d r 0 + hits B d r 1 := by
  obtain ⟨x,rfl,rfl,_,_⟩ := (written u fit h done fixed0 a).mp wr
  have before := x.row.actual.address
  rw [sizeEq,hits_eq] at before
  exact before

theorem complete (fixed0 : OnGraph model) (le : m ≤ k) :
    (∃ a, regularAt aug0 a (.inl (.inl (((model).source.m d).addr (.output r j f))))) ↔ j < hits B d r 0 + hits B d r 1 := by
  refine ⟨fun ⟨_,wr⟩ => limit u fit h done fixed0 wr,?_⟩
  intro inside
  obtain ⟨w,wr,reg,loc⟩ := (footprint model d r j f).mpr inside
  have active : Live model q k (.inl w) := (Join.full_iff fixed0 q k).mpr le _
  refine ⟨.inl (.inl (.inl w)),(projectedOutput u fit h done _).mpr ?_⟩
  exact ⟨_,rfl,_root_.W2.Mask.wr.mpr ⟨active,wr⟩,fun init => reg init.2,loc⟩

/-- Read preservation on an untouched region needs only consistency,
not an order, polling or extra edges. It does not presume a read exists. -/
theorem preservation {E D : Type} {P : Program E D Nat} {Z : Execution E Nat}
    {loc : D} (noneHere : ¬ ∃ a, regularAt P a loc) (ok : Consistent P Z)
    {a : E} (rd : P.access a = .read) (addr : P.address a = loc) :
    P.initializes (Z.readsFrom a) ∧ Z.readValue a = P.writeValue (Z.readsFrom a) ∧
      ∀ prior, (∀ w, P.initializes w → P.address w = loc → P.writeValue w = prior) →
        Z.readValue a = prior := by
  have eq := (ok.rfSameAddress rd).trans addr
  have init : P.initializes (Z.readsFrom a) :=
    Classical.byContradiction fun no => noneHere ⟨_,ok.rfIsWrite rd,no,eq⟩
  exact ⟨init,ok.valueAgreement rd,fun _ all => (ok.valueAgreement rd).trans (all _ init eq)⟩

#assert_proof_axioms support
#assert_proof_axioms limit
#assert_proof_axioms complete
#assert_proof_axioms preservation
#print axioms preservation
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
