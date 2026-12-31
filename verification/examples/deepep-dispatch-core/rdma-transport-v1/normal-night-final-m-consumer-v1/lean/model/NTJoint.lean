import NWRealize
import NWPair
import NTWire
import NTReceipt

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader get)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 300000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "md0" => W2.Rise.model u fit h done
local notation "E0" => Carrier md0 p ⊕ Pulse.Node

local notation "cal0" => WireBridge.slice md0 p
local notation "num0" => mixedSerial u fit h done p
local notation "q0" => mixedQuiet u fit h done p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution


variable {log0 : Execution Pulse.Node Nat}

/-- Control-writer history adds paths into control writes or through
    pre-existing observed targets. Neither can end at an ingress byte. -/
theorem issuedQuiet {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (a b : E0) (edge : ((Definite.issuedRun u fit h done p H Y)).cause a b) : ¬q0 b := by
  have finish (i j : E0) (step : Fuse.blocks Y.cause (Pulse.run v n).cause
      (WireBridge.carry md0 p H) (WireBridge.observe md0 p H) i j) : ¬q0 j := by
    cases j with
    | inr r => exact fun out => out True.intro
    | inl y =>
      cases i with
      | inl x => exact noTail u fit h done fixed0 g x y step
      | inr r =>
        have hit : WireBridge.observe md0 p H r y := step
        exact observedTarget u fit h done fixed0 g hit.2.2
  have path (i j : E0) (e : Fuse.Path Y (Pulse.run v n) (WireBridge.carry md0 p H)
      (WireBridge.observe md0 p H) i j) : ¬ q0 j := by
    cases e with
    | one hit => exact finish _ _ hit
    | next _ hit => exact finish _ _ hit
  rcases edge with old | ⟨m,version,same|tail⟩
  · exact path a b old
  · subst b
    cases m with
    | inr r => exact fun out => out True.intro
    | inl j => cases a <;> cases version
  exact path m b tail

theorem issuedBytes {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y) :
    ByteTighten.Data (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0 := by
  have d := mixedData u fit h done fixed0 g
  exact ⟨(issuedSeries u fit h done fixed0 g).valid,d.closed,issuedQuiet u fit h done fixed0 g,d.co,d.rf⟩

/-- Every compatible byte comparison and the stronger issued order use
    one old-event projection. The log has no extra prior versions: no
    new comparison can start at a control operation. -/
theorem joinProjection {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) {Z : Execution E0 Nat}
    (series : Receipt.Series (WireBridge.code md0 p H) Z cal0) (same : Z.cause=((ByteTighten.clipped (ByteTighten.extend (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0) cal0)).cause) :
    (∃ V, Receipt.Series (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) V (Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ∧ Fuse.dataPart V=Z) ∧
      WireBridge.Window v n log0 Z ∧ (∀ a b, ((WireBridge.run md0 p H Y)).cause a b → Z.cause a b) := by
  have base := issuedSeries u fit h done fixed0 g
  have keep : ∀ i j, ((Definite.issuedRun u fit h done p H Y)).cause i j → Z.cause i j := by
    intro i j edge
    rw [same]
    exact ⟨ByteTighten.old edge,ByteTighten.compatibleCause base.past edge⟩
  have clock := (armedConcrete u fit h done fixed0 g log).2.2.2.2.2.2
  refine ⟨(Receipt.series_iff _ _ _ _).mpr ⟨series,?_⟩,?_,
    fun i j edge => keep i j (issuedCovers u fit h done i j edge)⟩
  · rintro i j (left|right)
    · exact keep i j (issuedBound u fit h done fixed0 g log i j left)
    rw [same]
    exact ⟨ByteTighten.added right.1.1,right.1.2⟩
  intro r rd a wr key pos lt edge
  rw [same] at edge
  have visible : ¬ q0 (.inr a) := fun hidden => hidden True.intro
  exact clock r rd a wr key pos lt ((ByteTighten.outside visible).mp edge.1)

theorem jointReference {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) :
    ∃ V, Receipt.Series (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) V (Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ∧
      let Z := Fuse.dataPart V
      WireBridge.Window v n log0 Z ∧ Z.readsFrom=((WireBridge.run md0 p H Y)).readsFrom ∧
      Z.readValue=((WireBridge.run md0 p H Y)).readValue ∧ Z.coherence=((WireBridge.run md0 p H Y)).coherence ∧
      (∀ a b, ((WireBridge.run md0 p H Y)).cause a b → Z.cause a b) ∧ Z.cause=((ByteTighten.clipped (ByteTighten.extend (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0) cal0)).cause := by
  have base := issuedSeries u fit h done fixed0 g
  have ok := ByteTighten.clipValid (issuedBytes u fit h done fixed0 g) base.past base.cuts
  obtain ⟨⟨V,s,eq⟩,win,keep⟩ := joinProjection u fit h done fixed0 g log
    (Z:=(ByteTighten.clipped (ByteTighten.extend (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0) cal0)) ⟨ok.ok,ok.past,ok.cuts⟩ rfl
  refine ⟨V,s,?_⟩
  rw [eq]
  exact ⟨win,rfl,rfl,rfl,keep,rfl⟩

theorem jointReads {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    (fixed0 : OnGraph md0) (g : Join.Recorded md0 p H Y)
    (log : Poll.Tape v n log0) {r : E0} {k : Nat} (rd : (cutP (WireBridge.code md0 p H) (cal0 k)).access r=.read)
    (w : E0) (quiet : q0 r) (early : ByteTighten.Early (WireBridge.code md0 p H) num0 cal0 r w) :
    ∃ V, Receipt.Series (Receipt.code (WireBridge.code md0 p H) (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) V (Receipt.cut cal0 (Receipt.union (Definite.allRequests u fit h done p H log0) (ByteTighten.requests (WireBridge.code md0 p H) q0 num0 cal0))) ∧
      let Z := Fuse.dataPart V
      WireBridge.Window v n log0 Z ∧ Z.cause=((ByteTighten.clipped (ByteTighten.extend (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0) cal0)).cause ∧ Z.coherence=((WireBridge.run md0 p H Y)).coherence ∧
      (∀ a b, ((WireBridge.run md0 p H Y)).cause a b → Z.cause a b) ∧ Z.readsFrom r=w ∧ Z.readValue r=((WireBridge.code md0 p H)).writeValue w ∧
      Z.readsFrom r≠((WireBridge.run md0 p H Y)).readsFrom r ∧
      ∀ i, i≠r → Z.readsFrom i=((WireBridge.run md0 p H Y)).readsFrom i ∧ Z.readValue i=((WireBridge.run md0 p H Y)).readValue i := by
  obtain ⟨live,rd0⟩ := _root_.W2.Mask.rd.mp rd
  have plain : ¬ ((WireBridge.code md0 p H)).acquire r :=
    fun hq => (Definite.mixedInert u fit h done fixed0 g k r rd quiet).1 ⟨live,hq⟩
  have base := issuedSeries u fit h done fixed0 g
  let Z := ByteTighten.redirect (WireBridge.code md0 p H) (ByteTighten.clipped (ByteTighten.extend (WireBridge.code md0 p H) (Definite.issuedRun u fit h done p H Y) q0 num0) cal0) r w
  obtain ⟨ok,eq,co,rf,rv,ne,other⟩ := ByteTighten.install
    (issuedBytes u fit h done fixed0 g) base.past base.cuts quiet rd0 plain early
  obtain ⟨⟨V,s,proj⟩,win,keep⟩ := joinProjection u fit h done fixed0 g log
    (Z:=Z) ⟨ok.ok,ok.past,ok.cuts⟩ eq
  refine ⟨V,s,?_⟩
  rw [proj]
  exact ⟨win,eq,co,keep,rf,rv,ne,other⟩

#assert_proof_axioms issuedQuiet
#assert_proof_axioms issuedBytes
#assert_proof_axioms joinProjection
#assert_proof_axioms jointReference
#assert_proof_axioms jointReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
