import EVFreeData
import EVPayload

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC (Read readOf)
open EveningC.SerialCut (prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 720000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t k : Nat}


variable {i j : Event p} {r0 w w' : Carrier z p} {Z : Execution (Carrier z p) Nat}
local notation "rule" => Join.guarded u h.cold p m
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "PG" => added z p rule H
local notation "PC" => _root_.W2.Mask.program PG (Live z p k)
local notation "YC" => _root_.W2.Mask.execution Y (Live z p k)
local notation "base" => EveningC.SerialCut.program sch

open CommVerify.DeepEP.Normal (Use XWord)

theorem freeValue (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (x : Visit v d m) (finished : x.clock.finish < k) (f : F) :
    reconstruct z p Z x f = resultWord u x f := by
  have slots (t : Use) :
      Z.readValue (node z p x (.slot t)) = Y.readValue (node z p x (.slot t)) :=
    (freeData fixed0 g ok x (.slot t) ((nodeGate fixed0 p x (.slot t) k).mpr finished)).2.1
  have tiles (b : XWord) :
      Z.readValue (node z p x (.tile b)) = Y.readValue (node z p x (.tile b)) :=
    (freeData fixed0 g ok x (.tile b) ((nodeGate fixed0 p x (.tile b) k).mpr finished)).2.1
  refine Eq.trans ?_ (rebuilt x g f)
  have bytes (t : Use) : octet Z (node z p x (.slot t)) = octet Y (node z p x (.slot t)) := by
    funext i
    unfold octet
    rw [slots]
  simp only [reconstruct,bytes,tiles]

/-- The output reader that is also a logical event requires no
comparison-edge hypothesis. -/
theorem freeHost (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z) (x : Visit v d m) (f : F) (w : Carrier z p) (a : Nat) :
    Read PC Z (.inl (DHost.sample (z.observers.host d) x.row f)) w a ↔
      m ≤ k ∧ w = emitter z p x f ∧ a = resultWord u x f := by
  have gate := ((fieldAt fixed0 g x f).readback k w a).1
  rw [← fixed0.host d x.row f] at gate ⊢
  let e : Carrier z p := .inl ((z.source.m d).read x.row (.output f))
  let out := emitter z p x f
  have src : Y.readsFrom e = out := (joinedValues g d x.row).source (.output f)
  have restore (read : (PC).access e = .read) : (YC).cause out e := by
    obtain ⟨live,rd⟩ := _root_.W2.Mask.rd.mp read
    let port : Channel.Port v m := ⟨d,x,.data (.output f)⟩
    have po := SourceReads.directRead g (i := port.rd p) (a := e) (Channel.Image.rd port) rd
    rw [src] at po
    have cause := g.actual.valid.programOrderCausal po
    exact ⟨g.past k _ _ cause live,live,cause⟩
  constructor
  · intro hit
    have force := freeData fixed0 g ok x (.output f) (_root_.W2.Mask.rd.mp hit.read).1
    have eq : w = out := hit.source.symm.trans force.1
    subst w
    exact gate.mp (readOf (g.actual.restriction k) hit.read (restore hit.read) src
      (force.2.1.symm.trans hit.loaded))
  intro expected
  have hit := gate.mpr expected
  have force := freeData fixed0 g ok x (.output f) (_root_.W2.Mask.rd.mp hit.read).1
  have eq : w = out := expected.2.1
  subst w
  exact readOf ok hit.read force.2.2 force.1 (force.2.1.trans hit.loaded)

#assert_proof_axioms freeValue
#assert_proof_axioms freeHost
#print axioms freeHost
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
