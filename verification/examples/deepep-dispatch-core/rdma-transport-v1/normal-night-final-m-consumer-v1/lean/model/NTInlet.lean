import NTGate
import NTActual
import NTChain
import NWRails

/-! Follow one physical byte through the same cut as the word observations. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Definite
set_option maxRecDepth 65536
set_option maxHeartbeats 320000

private theorem repackInlet {a : CommVerify.DeepEP.Normal.Chain.Channel}
    {ok : a.Valid} {c : D} {p q : a.Packing} (eq : p = q) (j : a.Joint ok c p) (s : D)
    (r : Reader) (i : a.T s) (b : ByteIx) (x : j.flow.E s)
    (same : (j.flow.graph s).take r true i b = x) :
    ((Original.changePack eq j).flow.graph s).take r true i b =
      ByteIndex.repackEvent eq j s x := by
  cases eq
  exact same

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "z" => W2.Rise.model u fit h done
local notation "event0" => IngressLabel.event u fit h done
local notation "ch0" => channels u h done fit
local notation "parts0" => Original.parts ch0 (Entrance.run ch0)
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

theorem nativeInlet (d : D) (r : Reader) (j : (Consumer.plan ch0 d).Event r) (b : ByteIx) :
    ((z).placed.received d).ingress j b =
      event0 d j.1 (Capture.origin (Consumer.plan ch0 d) j).1
        (.take r true (Capture.index (Consumer.plan ch0 d) j) b) := by
  let c := j.1
  let s := (Capture.origin (Consumer.plan ch0 d) j).1
  let i := Capture.index (Consumer.plan ch0 d) j
  change ByteIndex.embed u fit h done d c s (((parts0 d c).flow.graph s).take r true i b) =
    ByteIndex.embed u fit h done d c s (ByteIndex.memEvent u fit h done d c s (.take r true i b))
  apply congrArg (ByteIndex.embed u fit h done d c s)
  exact repackInlet (Original.packing ch0 d c) (((Entrance.run ch0) d).run c) s r i b _ rfl

local notation "actors" => Carrier z p ⊕ Pulse.Node
local notation "times" => WireBridge.slice z p
variable {d : D} {k : Nat}

/-- The two data obligations are independent of the control read values. -/
def DataCut (q : Posting v) (J : Checks q → (z).source.g.E) (cut : Nat)
    (T : Execution (Carrier z q ⊕ Pulse.Node) Nat) :=
  let dates := WireBridge.slice z q
  let P := maskP (WireBridge.code z q J) (dates cut)
  Consistent P T ∧ ByteTighten.Links P (mixedQuiet u fit h done q)
    (mixedSerial u fit h done q) dates T ∧ Enforces u fit h done q J cut (Fuse.dataPart T)

/-- A real read in a synchronized projection, with its own ticket as
    writer even at a cut where a later write has landed. -/
theorem inletRead {H : Checks p → (z).source.g.E} {Y : Execution (Carrier z p) Nat}
    (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    {T : Execution actors Nat} (slice : DataCut u fit h done p H k T)
    (d c s : D) (r : Reader) (i : ((Consumer.plan ch0 d).chan c).T s) (b : ByteIx) :
    let P := maskP (WireBridge.code z p H) (times k)
    let a : actors := .inl (.inl (event0 d c s (.take r true i b)))
    let w : actors := .inl (.inl (event0 d c s (.put i b)))
    P.access a = .read →
      EveningC.Read P T a w (Y.readValue (.inl (event0 d c s (.take r true i b)))) := by
  intro P a w read
  obtain ⟨valid,links,_⟩ := slice
  have named : (WireBridge.run z p H Y).readsFrom a = w :=
    congrArg Sum.inl ((g.actual.physicalData (event0 d c s (.take r true i b))).1.trans
      (congrArg Sum.inl (IngressLabel.takeLabel u fit h done d c s r true i b).2.2.2))
  have quiet : mixedQuiet u fit h done p a :=
    IngressLabel.unexposed u fit h done d c s (.take r true i b)
  obtain ⟨_,_,_,_,_,forced⟩ := originalGap u fit h done fixed0 g quiet read
  have before : T.cause ((WireBridge.run z p H Y).readsFrom a) a := forced T valid links
  rw [named] at before
  rcases byteAlternatives u fit h done fixed0 g valid links d c s r true i b read with yes | bad
  · exact EveningC.readOf valid read before (yes.1.trans named) yes.2
  exact False.elim (Bool.false_ne_true bad.1.symm)

/-- A physical ingress read precedes the actual fill. If the output
    put has appeared then the same byte is already read and precedes
    that put through this fill and the selected buffer read. -/
def Spans (q : Posting v) (J : Checks q → (z).source.g.E)
    (Z : Execution (Carrier z q) Nat) (cut : Nat) (T : Execution (Carrier z q ⊕ Pulse.Node) Nat)
    {d : D} (x : Visit v d n) (j : (Consumer.plan ch0 d).Event x.row.r) (b : ByteIx) (f t : F) :=
  let s := (Capture.origin (Consumer.plan ch0 d) j).1
  let i := Capture.index (Consumer.plan ch0 d) j
  let ingress := ((z).placed.received d).ingress j b
  let pos := event0 d j.1 s (.put i b)
  let fill := (z).source.write d x.row f
  let pull := (z).source.read d x.row f
  let out := ((z).placed.received d).ev j.1 x.row.r (.put j.2 t)
  let P := maskP (WireBridge.code z q J) (WireBridge.slice z q cut)
  let up : (z).source.g.E → Carrier z q ⊕ Pulse.Node := fun e => .inl (.inl e)
  (BytePath z q J Z x b ↔ b.val < 1576) ∧
    (P.access (up ingress)=.read ↔ x.clock.copy < cut) ∧
    (Needed u fit h done q J cut ingress fill ↔ x.clock.copy < cut) ∧
    (Needed u fit h done q J cut pull out ↔ Live z q cut (.inl out)) ∧
    (x.clock.copy < cut →
      EveningC.Read P T (up ingress) (up pos) (Z.readValue (.inl ingress)) ∧
      T.cause (up ingress) (up fill) ∧ T.cause (up fill) (up pull)) ∧
    (Live z q cut (.inl out) → x.clock.copy < cut ∧
      T.cause (up pull) (up out) ∧ T.cause (up pos) (up out))

theorem spans {H : Checks p → (z).source.g.E} {Y : Execution (Carrier z p) Nat}
    (whole : Definite.Observations u fit h done p H Y)
    {T : Execution actors Nat} (slice : DataCut u fit h done p H k T)
    (x : Visit v d n) (j : (Consumer.plan ch0 d).Event x.row.r)
    (link : DLayout.RowLink v n d x.row.r (Consumer.plan ch0 d) x.row.item j)
    (b : ByteIx) (f t : F) : Spans u fit h done p H Y k T x j b f t := by
  have g := whole.call.result.recorded
  have fixed0 := whole.call.result.strength.fixed
  have ok := slice.1
  have enf := slice.2.2
  have step := (journey u fit h done whole ok x).2.1 f
  obtain ⟨left,right,both⟩ := Definite.bothNeeded u fit h done (k:=k) g x j link b f t
  have access := IngressAccess.selectedByte u fit h done g x j link b
  have eq := nativeInlet u fit h done d x.row.r j b
  unfold Spans
  intro s i ingress pos fill pull out P up
  change ingress = event0 d j.1 s (.take x.row.r true i b) at eq
  have timing : P.access (up ingress)=.read ↔ x.clock.copy < k := by
    rw [eq]
    exact access.1 k
  have actual (tick : x.clock.copy < k) :
      EveningC.Read P T (up ingress) (up pos) (Y.readValue (.inl ingress)) := by
    rw [eq] at timing ⊢
    exact inletRead u fit h done fixed0 g slice d j.1 s x.row.r i b (timing.mpr tick)
  have first (tick : x.clock.copy < k) : T.cause (up ingress) (up fill) := enf _ _ (left.mpr tick)
  have middle (tick : x.clock.copy < k) : T.cause (up fill) (up pull) :=
    ((step.2.2 tick).1).earlier
  refine ⟨access.2.2,timing,left,right,fun tick => ⟨actual tick,first tick,middle tick⟩,?_⟩
  intro live
  have last : T.cause (up pull) (up out) := enf _ _ (right.mpr live)
  have tick := left.mp (both (right.mpr live))
  exact ⟨tick,last,ok.causeTrans (actual tick).earlier
    (ok.causeTrans (first tick) (ok.causeTrans (middle tick) last))⟩

#assert_proof_axioms repackInlet
#assert_proof_axioms nativeInlet
#assert_proof_axioms inletRead
#assert_proof_axioms spans
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
