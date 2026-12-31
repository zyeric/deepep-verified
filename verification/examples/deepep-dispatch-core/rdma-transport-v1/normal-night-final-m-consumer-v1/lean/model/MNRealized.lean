import MNSlice
import MNProject

/-! A concrete witness on the common projection. The same augmented
execution works at every cut. After fixing it, any source execution
admitting the logical transfer can be used. The old graph need not
itself witness the stronger program. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
open CommVerify.EventGraph (Program Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (AtRead Provider)
open _root_.W2.Stream (Posting Event byCut prefixAt)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
open Definite (allRequests StopsAt)
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000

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


def Realized (cold : v.state 0 = Pair.initial B) (n : Nat) (q : Posting t)
    (H : Checks q → (z0).source.g.E) (Y : Execution (Carrier z0 q) Nat)
    (Z : Execution (Carrier z0 q ⊕ Pulse.Node) Nat) :=
  let P := WireBridge.code z0 q H
  let Q := WireBridge.run z0 q H Y
  let U := WireBridge.slice z0 q
  let R := ByteTighten.requests P (ByteFace.mixedQuiet u fit h done q)
    (ByteFace.mixedSerial u fit h done q) U
  ∀ X, Poll.Tape t m X →
    let J := Receipt.union (allRequests u fit h done q H X) R
    let E := Receipt.lift J Z
    let F := Receipt.cut U J
    Receipt.Series (Receipt.code P J) E F ∧ Fuse.dataPart E = Z ∧
      Definite.Stops t m X Z ∧ ByteFace.Open.NextLimit u fit h done q H m Z ∧
      (∀ k, Same (maskP (Receipt.code P J) (F k)) (maskX E (F k)) (Receipt.lift J Q)) ∧
      ∀ k, k ≤ n →
        let C := maskX Z (U k)
        ByteFace.Open.Snapshot u fit h done cold k q H Y X C ∧
        Prefix.Answers u fit h done v q H k C ∧
        Inspected u fit h done v q H Y k C ∧
        ∀ p : Posting v, ∀ A : Execution (Event p) Nat, ∀ b, k ≤ b → b ≤ n →
          Prefix.SameRun u fit h done cold q H Y b A →
            Prefix.AtOnce u fit h done cold q H Y k A X C

theorem realized {Z : Execution ev0 Nat} (family : Supports u fit h done q H Y Z)
    (laws : Rules u fit h done cold n q H Y) :
    Realized u fit h done cold n q H Y Z := by
  unfold Realized
  intro P Q U R X tape J E F
  obtain ⟨run,ident,stop,each⟩ := family.2.2.2.2.2 X tape
  obtain ⟨test,cuts⟩ := laws X tape
  have matchAll := fun k => (each k).2
  have limit := ((test E run).mp matchAll).2
  refine ⟨run,ident,stop,limit,matchAll,?_⟩
  intro k le C
  have pass := (each k).1
  obtain ⟨snap,_,_,answers,_,_,_,full,uses⟩ := cuts k le _ (run.cuts k)
  exact ⟨snap,answers.mp pass,(full pass).1,uses⟩

#assert_proof_axioms realized
#print axioms realized
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open
