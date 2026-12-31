import EVByteJoined

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "quiet0" => dormant u fit h done p
local notation "serial0" => serial u fit h done p

/-- No reference RF, coherence or values are parameters of this test. -/
def Rules (p : Posting v) (H : Checks p → (model0).source.g.E) (k : Nat)
    (Z : Execution (Carrier model0 p) Nat) :=
  Enforces u fit h done p H k Z ∧
    ∀ i j, ByteTighten.Local (cutP (added model0 p (Join.guarded u h.cold p n) H) ((Live model0 p) k)) (dormant u fit h done p) (serial u fit h done p) i j → Z.cause i j

theorem covers {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z) :
    (∀ a b, ((cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k))).cause a b → Z.cause a b) ↔ Rules u fit h done p H k Z := by
  constructor
  · intro all
    refine ⟨(Definite.preserves u fit h done fixed0 g ok).mp ?_,?_⟩
    · exact fun i j e => all i j ⟨e.1,e.2.1,.inr (.inl e.2.2)⟩
    exact fun i j e => all i j ((ByteTighten.cutCause (g.past k)).mpr (.inl e))
  rintro ⟨base,extra⟩ a b edge
  have prior := (Definite.preserves u fit h done fixed0 g ok).mpr base
  exact ByteTighten.least (R := Z.cause) (fun _ _ _ => ok.causeTrans) prior extra a b
    ((ByteTighten.cutCause (g.past k)).mp edge)

theorem recovery {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (ok : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z) (hard : Rules u fit h done p H k Z) :
    Z.coherence = ((cutY Y (live0 k))).coherence ∧
    ∀ r, ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).access r = .read →
       Z.readsFrom r = Y.readsFrom r ∧ Z.readValue r = Y.readValue r := by
  obtain ⟨oldCo,oldRead⟩ := Definite.readBack u fit h done fixed0 g ok hard.1
  have narrow := ByteTighten.masked (actual u fit h done fixed0 g) (g.actual.restriction k)
  obtain ⟨newCo,newRead⟩ := ByteTighten.readBack narrow ok hard.2
  constructor
  · funext i j
    apply propext
    by_cases seen : visible0 j
    · exact oldCo i j seen
    exact newCo i j seen
  intro r rd
  by_cases seen : visible0 r
  · exact oldRead r seen rd
  exact newRead r seen rd

theorem witnessAt {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) : Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) (cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k)) ∧ Rules u fit h done p H k (cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k)) := by
  have ok := ByteTighten.oneCut (actual u fit h done fixed0 g) (g.actual.restriction k)
  exact ⟨ok,(covers u fit h done fixed0 g ok).mp (fun _ _ => id)⟩

theorem common {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (a b : actor0) :
    ((cutY (ByteTighten.extend (added model0 p (Join.guarded u h.cold p n) H) Y quiet0 serial0) (live0 k))).cause a b ↔
    ∀ Z : Execution actor0 Nat, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Z → Rules u fit h done p H k Z → Z.cause a b := by
  obtain ⟨ok,hard⟩ := witnessAt u fit h done fixed0 g k
  exact ⟨fun edge _ z r => (covers u fit h done fixed0 g z).mpr r _ _ edge,fun all => all _ ok hard⟩

#assert_proof_axioms covers
#assert_proof_axioms recovery
#assert_proof_axioms witnessAt
#assert_proof_axioms common
#print axioms recovery
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
