import MNJoint

/-! Agreement on the unprojected program includes the release/acquire
signals themselves. At an unfinished cut the one-test rule is necessary
and sufficient even for a comparison supplied only on that cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 7600000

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

def Same {E D : Type} (P : Program E D Nat) (U Z : Execution E Nat) :=
  ∀ a, P.access a = .read →
    U.readsFrom a = Z.readsFrom a ∧ U.readValue a = Z.readValue a

theorem source {E D : Type} {P : Program E D Nat} {R : E → E → Prop}
    {U : Nat → E → Prop} {Z : Execution (Receipt.Event R) Nat}
    (ok : Consistent (maskP (Receipt.code P R) (Receipt.cut U R k)) Z)
    {a : E} (rd : (maskP P (U k)).access a = .read) :
    Z.readsFrom (.inl a) = .inl ((Fuse.dataPart Z).readsFrom a) :=
  Fuse.dataOrigin (P := P) (Q := Receipt.wire (Receipt.Index R))
    (L := Receipt.send R) (R := Receipt.take R)
    (U := U) (V := Receipt.front U R) (k := k) ok rd

theorem same_iff {E D : Type} {P : Program E D Nat} {R : E → E → Prop}
    {U : Nat → E → Prop} {Z : Execution (Receipt.Event R) Nat} {T : Execution E Nat}
    (ok : Consistent (maskP (Receipt.code P R) (Receipt.cut U R k)) Z) :
    Same (maskP (Receipt.code P R) (Receipt.cut U R k)) Z (Receipt.lift R T) ↔
      Same (maskP P (U k)) (Fuse.dataPart Z) T := by
  constructor
  · intro all a rd
    have test := all (.inl a) rd
    exact ⟨Sum.inl.inj ((source ok rd).symm.trans test.1),test.2⟩
  intro all a rd
  cases a with
  | inl r =>
    obtain ⟨rf,val⟩ := all r rd
    exact ⟨(source ok (a := r) rd).trans (congrArg Sum.inl rf),val⟩
  | inr port =>
    have live := _root_.W2.Mask.rd.mp rd
    cases port with
    | put j =>
      have false0 : CommVerify.EventGraph.Access.write = .read := live.2
      contradiction
    | get j =>
      have result := Receipt.receipt ok j live.1
      exact ⟨result.1,result.2.1⟩

theorem allOpen (same : Viability.PairedSame v t n) (early : k ≤ n)
    (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (ok : Consistent part0 V) (pending : ¬ v.Finished k) :
    StopsAt t m k X C0 ↔ Same part0 V (Receipt.lift both0 Y0) :=
  (prefixExact u fit h done same early g log ok pending).trans (same_iff ok).symm

/-- No common completion of the two comparison executions is assumed.
The shared full reference, its posting and tape are fixed. -/
theorem intersection (same : Viability.PairedSame v t n) (early : k ≤ n)
    (g : Resolved z0 q H Y) (log : Poll.Tape t m X)
    (ok : Consistent part0 V) (pending : ¬ v.Finished k) (guard : StopsAt t m k X C0)
    {Z : Execution (Receipt.Event both0) Nat}
    (old : j ≤ n) (valid : Consistent (maskP arm0 (time0 j)) Z) (openJ : ¬ v.Finished j)
    (test : StopsAt t m j X (Fuse.dataPart Z))
    (a : Receipt.Event both0) (here : (part0).access a = .read)
    (there : (maskP arm0 (time0 j)).access a = .read) :
    V.readsFrom a = Z.readsFrom a ∧ V.readValue a = Z.readValue a := by
  have left := (allOpen u fit h done same early g log ok pending).mp guard a here
  have right := (allOpen u fit h done same old g log valid openJ).mp test a there
  exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩

#assert_proof_axioms source
#assert_proof_axioms same_iff
#assert_proof_axioms allOpen
#assert_proof_axioms intersection
#print axioms intersection
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
