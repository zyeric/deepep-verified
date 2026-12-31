import EVSevenTrace
import EVFreeProfile

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 850000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution
local notation "msk" => Live model0 p
local notation "joinedP" f:arg l:arg => _root_.W2.Mask.program (WireBridge.code model0 p f)
    (WireBridge.slice model0 p l)
local notation "joinedY" f:arg x:arg l:arg => _root_.W2.Mask.execution (WireBridge.run model0 p f x)
    (WireBridge.slice model0 p l)

local notation "Q0" a:arg x:arg f:arg => fetchAt u fit h done a x f
local notation "E0" a:arg x:arg f:arg => deliveredAt u fit h done a x f

local notation "fullP" a:arg => WireBridge.code model0 p a
local notation "fullX" a:arg b:arg => WireBridge.run model0 p a b
local notation "EL" a:arg => Carrier model0 a ⊕ Node

local notation "at0" a:arg l:arg => WireBridge.slice model0 a l
local notation "front" a:arg x:arg l:arg => cutY x (WireBridge.slice model0 a l)
local notation "A0" => D → R → S → Nat → F → Prop

/-- The comparison execution for a single mixed cut may be chosen
independently. The variations, in contrast, use one execution for all cuts. -/
structure Observations (a : Posting v) (f : Checks a → (model0).source.g.E)
    (X : Execution (Carrier model0 a) Nat) : Prop extends Certified u fit h done a f X where
  matched : ∀ k T, Consistent (cutP (WireBridge.code model0 a f) (at0 a k)) T →
    ∀ i b, Match model0 a i b →
      (cutP (WireBridge.code model0 a f) (at0 a k)).access (.inl b) = .read →
      Read (cutP (WireBridge.code model0 a f) (at0 a k)) T
        (.inl b) (.inl (X.readsFrom b)) (X.readValue b)
  hosts : ∀ k T, Consistent (cutP (WireBridge.code model0 a f) (at0 a k)) T →
    ∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
      HostRows u fit h done a f X k T d r s t j
  tables : ∀ k T, Consistent (cutP (WireBridge.code model0 a f) (at0 a k)) T →
    ((∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
      Reports u fit h done a f X k T d r s t j) ↔ QueueOrder u fit h done a k T)
  choices : ∀ d, ∀ x : Visit v d n, ∀ b k, n ≤ k →
    ∃ w, FetchPair (cutP (WireBridge.code model0 a f) (at0 a k)) (Q0 a x b) (E0 a x b) w ∧
      (front a (WireBridge.run model0 a f X) k).cause w (E0 a x b) ∧
      Read (cutP (WireBridge.code model0 a f) (at0 a k)) (front a (WireBridge.run model0 a f X) k)
        (Q0 a x b) (E0 a x b) (resultWord u x b)
  variants : ∀ U : A0, ∃ T, Profile u fit h done a f X U T

theorem observeCall {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} (main : Certified u fit h done p H Y) :
    Observations u fit h done p H Y := by
  have g := main.call.result
  have fixed0 := g.strength.fixed
  have record := g.recorded
  exact ⟨main,fun _ _ ok _ _ => freeLogical u fit h done fixed0 record ok,
    fun _ _ => hostQuery u fit h done g,fun _ _ => allQueries u fit h done g,
    fun _ x f _ => pairAt u fit h done fixed0 record x f,profiles u fit h done g⟩

#assert_proof_axioms observeCall
#print axioms observeCall
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
