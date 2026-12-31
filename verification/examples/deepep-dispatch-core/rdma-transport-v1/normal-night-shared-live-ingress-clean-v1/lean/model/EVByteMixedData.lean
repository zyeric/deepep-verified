import EVByteJoined
import EVUnread

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite
open Pulse (Node)
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "actor0" => Carrier model0 p
local notation "mix0" => Carrier model0 p ⊕ Node

def mixedQuiet (q : Posting v) (a : Carrier model0 q ⊕ Node) := ¬Named u fit h done q a
noncomputable def mixedSerial (q : Posting v) : (Carrier model0 q ⊕ Node) → Nat :=
  Sum.elim (serial u fit h done q) (fun _ => 0)

local notation "q0" => mixedQuiet u fit h done p
local notation "num0" => mixedSerial u fit h done p

/-- Every cross edge from control back to data ends either at an image
    of a checked write, or at an event with a native data predecessor. -/
theorem observedTarget {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    {r : Node} {a : actor0} (edge : WireBridge.UsedAt model0 p H r a) :
    ¬dormant u fit h done p a := by
  have checked (x : Checks p) : ¬dormant u fit h done p (.inl (H x)) :=
    fun out => out (imageVisible u fit h done (g.binds x))
  cases edge with
  | reserve named => exact checked _
  | send named _ => exact checked _
  | room x t =>
    obtain ⟨_,_,_,_,_,deposit,_,_,_,_,_⟩ := (g.visits _ x).route t.field t
    exact noTail u fit h done fixed0 g _ _ deposit
  | consume x =>
    obtain ⟨_,_,_,_,_,_,_,_,observe,_,_⟩ := (g.visits _ x).route .mask (.mask 0)
    exact noTail u fit h done fixed0 g _ _ observe

/-- Inspect the last block of an arbitrary nonempty path in the actual
    mixed execution. This includes paths starting in the control summand. -/
theorem mixedSilent {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (a b : mix0) (edge : ((WireBridge.run model0 p H Y)).cause a b) : ¬q0 b := by
  have finalStep (i j : mix0) (step : Fuse.blocks Y.cause (Pulse.run v n).cause
      (WireBridge.publish model0 p H) (WireBridge.observe model0 p H) i j) : ¬q0 j := by
    cases j with
    | inr y => exact fun out => out True.intro
    | inl y =>
      cases i with
      | inl x => exact noTail u fit h done fixed0 g x y step
      | inr r =>
        have hit : WireBridge.observe model0 p H r y := step
        exact observedTarget u fit h done fixed0 g hit.2.2
  change Fuse.Path Y (Pulse.run v n) (WireBridge.publish model0 p H)
    (WireBridge.observe model0 p H) a b at edge
  cases edge with
  | one hit => exact finalStep _ _ hit
  | next _ hit => exact finalStep _ _ hit

/-- The address sum separates controls even when the chosen data
    execution contains new paths through the control part. -/
theorem mixedData {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) :
    ByteTighten.Data (WireBridge.code model0 p H) (WireBridge.run model0 p H Y) q0 num0 := by
  have dat := actual u fit h done fixed0 g
  refine ⟨(canonicalExecution fixed0 g).full,?_,mixedSilent u fit h done fixed0 g,?_,?_⟩
  · rintro (a|a) (b|b) same
    · exact dat.closed a b (Sum.inl.inj same)
    · cases same
    · cases same
    · exact Iff.rfl
  · intro a b qb
    cases b with
    | inr b => exact False.elim (qb True.intro)
    | inl b =>
      cases a with
      | inl a =>
        constructor
        · intro co
          obtain ⟨wa,wb,eq,lt⟩ := (dat.co a b qb).mp co
          exact ⟨wa,wb,congrArg Sum.inl eq,lt⟩
        · rintro ⟨wa,wb,eq,lt⟩
          exact (dat.co a b qb).mpr ⟨wa,wb,Sum.inl.inj eq,lt⟩
      | inr a =>
        constructor
        · intro co
          exact False.elim co
        · rintro ⟨_,_,eq,_⟩
          cases eq
  · rintro (r|r) qr rd
    · exact dat.rf r qr rd
    · exact False.elim (qr True.intro)

#assert_proof_axioms observedTarget
#assert_proof_axioms mixedSilent
#assert_proof_axioms mixedData
#print axioms mixedData
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
