import MNFrameRule

/-! At every modeled address the masks allocate writes to one of
three disjoint sources. The original physical data program is kept
intact. The extra checks cannot write. The control inventory uses
the retained input prefix and the reference horizon. Initializers
are accounted for independently of regular stores. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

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


theorem signals (same : Viability.PairedSame v t n) (le : k ≤ n) (b : Pulse.Node) :
    (Pulse.live t m k b ∧ (Pulse.code t m).access b = .write) ↔
      Pulse.Writes v (min k m) b := by
  have cut := Cross.shorter same (Nat.le_trans (Nat.min_le_left k m) le)
  rw [Pulse.writeSame cut,Pulse.writeAt (n := m) (Nat.min_le_right k m),Pulse.wr]
  constructor
  · rintro ⟨live,wr⟩
    exact ⟨Nat.le_min.mpr ⟨live.1,((Pulse.writeAt (Nat.le_refl m)).mp wr).1⟩,wr⟩
  rintro ⟨early,wr⟩
  exact ⟨⟨Nat.le_trans early (Nat.min_le_left k m),.inl wr⟩,wr⟩

def Origin (v : Pair.Trace B) (k : Nat) (z : Supplied u fit h done)
    (q : Posting t) (J : (Carrier z q ⊕ Pulse.Node) → (Carrier z q ⊕ Pulse.Node) → Prop)
    (a : Receipt.Event J) (loc : (z.source.g.A ⊕ (D × Word)) ⊕ Receipt.Index J)
    (old : Prop) :=
  (∃ e, a = .inl (.inl (.inl e)) ∧ Live z q k (.inl e) ∧
    z.source.g.p.access e = .write ∧ loc = .inl (.inl (z.source.g.p.address e)) ∧
    (z.source.g.p.initializes e ↔ old)) ∨
  (∃ b, a = .inl (.inr b) ∧ Pulse.Writes v (min k m) b ∧
    loc = .inl (.inr (Pulse.key b)) ∧ (Pulse.clock b = 0 ↔ old)) ∨
  ∃ j, a = .inr (.put j) ∧ WireBridge.slice z q k j.val ∧ loc = .inr j ∧ ¬old

theorem allocation (same : Viability.PairedSame v t n) (le : k ≤ n)
    (a : Receipt.Event J) (loc : (model.source.g.A ⊕ (D × Word)) ⊕ Receipt.Index J)
    (old : Prop) :
    ((aug0).access a = .write ∧ (aug0).address a = loc ∧ ((aug0).initializes a ↔ old)) ↔
      Origin u fit h done v k model q J a loc old := by
  constructor
  · rintro ⟨wr,rfl,init⟩
    obtain ⟨live,write⟩ := _root_.W2.Mask.wr.mp wr
    have turn : (Receipt.code P0 J).initializes a ↔ old :=
      ⟨fun yes => init.mp ⟨live,yes⟩,fun yes => (init.mpr yes).2⟩
    rcases a with ((e|e)|b)|(j|j)
    · exact .inl ⟨e,rfl,live,write,rfl,turn⟩
    · change CommVerify.EventGraph.Access.read = .write at write
      contradiction
    · exact .inr (.inl ⟨b,rfl,(signals (m := m) same le b).mp ⟨live,write⟩,rfl,turn⟩)
    · exact .inr (.inr ⟨j,rfl,live,rfl,fun yes => turn.mpr yes⟩)
    change CommVerify.EventGraph.Access.read = .write at write
    contradiction
  rintro (⟨e,rfl,live,wr,rfl,turn⟩|⟨b,rfl,ctrl,rfl,turn⟩|⟨j,rfl,live,rfl,turn⟩)
  · exact ⟨_root_.W2.Mask.wr.mpr ⟨live,wr⟩,rfl,
      fun yes => turn.mp yes.2,fun yes => ⟨live,turn.mpr yes⟩⟩
  · obtain ⟨live,wr⟩ := (signals (m := m) same le b).mpr ctrl
    exact ⟨_root_.W2.Mask.wr.mpr ⟨live,wr⟩,rfl,
      fun yes => turn.mp yes.2,fun yes => ⟨live,turn.mpr yes⟩⟩
  exact ⟨_root_.W2.Mask.wr.mpr ⟨live,rfl⟩,rfl,
    fun yes => False.elim yes.2,fun yes => False.elim (turn yes)⟩

/-- A total partition over the enlarged address type. Entries in the
base plane are reported at the source program's own address granularity.
The case old = True recovers precisely the active initializing stores.
All other stores are covered by the test with old = False. -/
def Coverage (v : Pair.Trace B) (n : Nat) (z : Supplied u fit h done)
    (q : Posting t) (H : Checks q → z.source.g.E) :=
  ∀ k, k ≤ n → ∀ J,
    let P := maskP (Receipt.code (WireBridge.code z q H) J) (Receipt.cut (WireBridge.slice z q) J k)
    ∀ loc,
      (∀ a old, (P.access a = .write ∧ P.address a = loc ∧ (P.initializes a ↔ old)) ↔
        Origin u fit h done v k z q J a loc old) ∧
      (Protected P loc ↔ ¬ ∃ a, Origin u fit h done v k z q J a loc False)

theorem coverage (same : Viability.PairedSame v t n) : Coverage u fit h done v n model q H := by
  intro k le J P loc
  have eqv := allocation u fit h done (model := model) (H := H) (q := q) (J := J) same le
  refine ⟨fun a old => eqv a loc old,?_⟩
  constructor
  · rintro guarded ⟨a,actual⟩
    obtain ⟨wr,addr,reg⟩ := (eqv a loc False).mpr actual
    exact guarded.1 ⟨a,wr,reg.mp,addr⟩
  intro missing
  apply protect
  rintro ⟨a,wr,reg,addr⟩
  exact missing ⟨a,(eqv a loc False).mp ⟨wr,addr,reg,False.elim⟩⟩

#assert_proof_axioms coverage
#assert_proof_axioms signals
#assert_proof_axioms allocation
#print axioms allocation
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Frame
