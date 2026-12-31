import MNSignal

/-! One old-event projection works for all control tapes at once.
Changing the tape only changes the auxiliary notification program.
A path that reaches a data event through advanced control versions
still has a predecessor there in the original graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 12800000

variable {B : Launch} {v t : Pair.Trace B} {m n i j k b : Nat}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
    {p : Posting v} {q : Posting t}
    {X : Execution Pulse.Node Nat} {A : Execution (Event p) Nat}
    {d : D} {r : R} {f : F}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "z0" => W2.Rise.model u fit h done
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "ev0" => Carrier z0 q ⊕ Pulse.Node
local notation "cal0" => WireBridge.slice z0 q
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
local notation "P0" => WireBridge.code z0 q H
local notation "Y0" => WireBridge.run z0 q H Y
local notation "cut0" => maskP P0 (cal0 k)

local notation "quiet0" => ByteFace.mixedQuiet u fit h done q
local notation "seq0" => ByteFace.mixedSerial u fit h done q
local notation "pay0" => ByteTighten.requests P0 quiet0 seq0 cal0
local notation "both0" => Receipt.union (allRequests u fit h done q H X) pay0
local notation "arm0" => Receipt.code P0 both0
local notation "time0" => Receipt.cut cal0 both0
local notation "part0" => maskP arm0 (time0 k)
variable {V : Execution (Receipt.Event (Receipt.union (allRequests u fit h done q H X)
      (ByteTighten.requests (WireBridge.code (W2.Rise.model u fit h done) q H)
        (ByteFace.mixedQuiet u fit h done q) (ByteFace.mixedSerial u fit h done q)
        (WireBridge.slice (W2.Rise.model u fit h done) q)))) Nat}
local notation "C0" => Fuse.dataPart V

open ByteFace (mixedQuiet mixedSerial)
local notation "Q0" => Definite.issuedRun u fit h done q H Y
local notation "M0" => ByteTighten.clipped (ByteTighten.extend P0 Q0 quiet0 seq0) cal0

theorem receives (a : ev0) (b : Carrier z0 q)
    (edge : (Q0).cause a (.inl b)) : ∃ i, (Y0).cause i (.inl b) := by
  let R := WireBridge.carry z0 q H
  let S := WireBridge.observe z0 q H
  have last (i : ev0)
      (hit : Fuse.blocks Y.cause (Pulse.run t m).cause R S i (.inl b)) :
      ∃ j, (Y0).cause j (.inl b) := by
    refine ⟨i,?_⟩
    apply Fuse.Path.one
    cases i <;> exact hit
  have final (i : ev0) (path : Fuse.Path Y (Pulse.run t m) R S i (.inl b)) :
      ∃ j, (Y0).cause j (.inl b) := by
    cases path with
    | one hit => exact last _ hit
    | next _ hit => exact last _ hit
  rcases edge with direct | ⟨mid,step,rfl|path⟩
  · exact final a direct
  · cases a <;> cases step
  exact final mid path

theorem issuedData (g : Resolved z0 q H Y) :
    ByteTighten.Data P0 Q0 quiet0 seq0 := by
  have base := ByteFace.mixedData u fit h done g.strength.fixed g.recorded
  have ok := Definite.issuedSeries u fit h done g.strength.fixed g.recorded
  refine ⟨ok.valid,base.closed,?_,base.co,base.rf⟩
  rintro a (b|b) hit
  · obtain ⟨i,step⟩ := receives u fit h done a b hit
    exact base.silent i _ step
  exact fun hidden => hidden True.intro

/-- The request proof uses the same concrete bound for both sides.
The new comparison edges cannot create predecessors before their
endpoints are present in the original calendar. -/
theorem obligations (g : Resolved z0 q H Y) (log : Poll.Tape t m X) :
    Receipt.Bound both0 M0 := by
  have fixed0 := g.strength.fixed
  have base := Definite.issuedSeries u fit h done fixed0 g.recorded
  have enough := Definite.issuedBound u fit h done fixed0 g.recorded log
  have ok := ByteTighten.clipValid (issuedData u fit h done g) base.past base.cuts
  rintro i j (need|need)
  · have edge := enough i j need
    exact ⟨ByteTighten.old edge,ByteTighten.compatibleCause base.past edge⟩
  exact ok.links i j need

def Supports (q : Posting t) (H : Checks q → (z0).source.g.E)
    (Y : Execution (Carrier z0 q) Nat) (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  let P := WireBridge.code z0 q H
  let Q := WireBridge.run z0 q H Y
  let U := WireBridge.slice z0 q
  let R := ByteTighten.requests P (mixedQuiet u fit h done q) (mixedSerial u fit h done q) U
  Receipt.Series P Z U ∧ Z.readsFrom = Q.readsFrom ∧ Z.readValue = Q.readValue ∧
  Z.coherence = Q.coherence ∧ (∀ i j, Q.cause i j → Z.cause i j) ∧
  ∀ X, Poll.Tape t m X →
    let J := Receipt.union (allRequests u fit h done q H X) R
    let E := Receipt.lift J Z
    Receipt.Series (Receipt.code P J) E (Receipt.cut U J) ∧
      Fuse.dataPart E = Z ∧ Definite.Stops t m X Z ∧
      ∀ k, StopsAt t m k X (maskX Z (U k)) ∧
        Same (maskP (Receipt.code P J) (Receipt.cut U J k))
          (maskX E (Receipt.cut U J k)) (Receipt.lift J Q)

theorem simultaneous (g : Resolved z0 q H Y) :
    ∃ Z, Supports u fit h done q H Y Z := by
  have base := Definite.issuedSeries u fit h done g.strength.fixed g.recorded
  have ok := ByteTighten.clipValid (issuedData u fit h done g) base.past base.cuts
  have old : Receipt.Series P0 M0 cal0 := ⟨ok.ok,ok.past,ok.cuts⟩
  refine ⟨M0,?_⟩
  unfold Supports
  intro P Q U R
  refine ⟨old,rfl,rfl,rfl,?_,?_⟩
  · intro i j edge
    have lifted := Definite.issuedCovers u fit h done i j edge
    exact ⟨ByteTighten.old lifted,ByteTighten.compatibleCause base.past lifted⟩
  intro L tape J E
  have family := Receipt.expand old (obligations u fit h done g tape)
  have tests := Definite.testsForJoint u fit h done tape family
  have good := tests.2.2.mpr (fun _ _ _ _ => rfl)
  refine ⟨family,rfl,good,?_⟩
  intro k
  refine ⟨tests.2.1.mp good k,(same_iff (family.cuts k)).mpr ?_⟩
  exact fun _ _ => ⟨rfl,rfl⟩

#assert_proof_axioms receives
#assert_proof_axioms issuedData
#assert_proof_axioms obligations
#assert_proof_axioms simultaneous
#print axioms simultaneous
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
