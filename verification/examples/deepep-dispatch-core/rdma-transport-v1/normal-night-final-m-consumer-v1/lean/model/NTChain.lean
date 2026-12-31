import EVFreeCall
import EVSourceWhole
import EVPayload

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
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

local notation "L0" => Live md0 p

open CommVerify.DeepEP.Normal (F Use)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open SourceVisit
open EveningC (Read)
open _root_.W2.Stream (Event)

variable {d : D} {k : Nat}

/-- One word and each of its four octets in the compared cut. The
    read is absent before its clock. Each active read gets its named
    same-row source, exact value, and actual causal predecessor. -/
def Leg (q : Posting v) (J : Checks q → (md0).source.g.E)
    (t : Nat) (U : Execution (Carrier md0 q ⊕ Pulse.Node) Nat)
    {d : D} (x : Visit v d n) (f : F) (src read : Carrier md0 q) (clock : Nat) :=
  let P := cutP (WireBridge.code md0 q J) (WireBridge.slice md0 q t)
  (P.access (.inl read) = .read ↔ clock < t) ∧
    (clock < t → Read P U (.inl read) (.inl src) ((u.bytes d).wire x.row f) ∧
      ∀ i : Fin 4, let b := EveningC.Fields.byte f i
                    let a := EveningC.Fields.packet (u.bytes d) x.row b
                    b.val < 1576 ∧ Nvl.Pack.octet (P.writeValue (.inl src)) i.val = a ∧
                      Nvl.Pack.octet (U.readValue (.inl read)) i.val = a)

theorem legAt {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    {T : Execution E0 Nat} (whole : Definite.Observations u fit h done p H Y)
    (ok : Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) T) {x : Visit v d n} {f : F}
    {key : Channel.Key} {writer reader : Carrier md0 p} {clock : Nat}
    {e : Event p} (mapped : Match md0 p e reader)
    (part : BytesAt md0 p H Y x f key writer reader clock) :
    Leg u fit h done p H k T x f writer reader clock := by
  obtain ⟨_,_,read,dates,_⟩ := part
  have g := whole.call.result.recorded
  have rule : (cutP (WireBridge.code md0 p H) (cal0 k)).access (.inl reader) = .read ↔ clock < k := by
    have live := (retained_iff (g.actual.restriction k) read).symm.trans (dates k)
    exact (_root_.W2.Mask.rd.trans
      ⟨fun active => live.mp active.1,fun tick => ⟨live.mpr tick,read.read⟩⟩)
  refine ⟨rule,?_⟩
  intro tick
  have leg := whole.matched k T ok e reader mapped (rule.mpr tick)
  rw [read.source,read.loaded] at leg
  exact ⟨leg,fun i => ⟨EveningC.Fields.useful f i,EveningC.Fields.wireByte leg.stored i,
    EveningC.Fields.wireByte leg.loaded i⟩⟩

def Journey (q : Posting v) (J : Checks q → (md0).source.g.E)
    (t : Nat) (U : Execution (Carrier md0 q ⊕ Pulse.Node) Nat)
    {d : D} (x : Visit v d n) :=
  let stage := Leg u fit h done q J t U x
  let e := node md0 q x
  stage .mask (e (.landing .mask)) (.inr (probe x q)) x.clock.inspect ∧
    (∀ f, stage f (e (.landing f)) (e (.load f)) x.clock.copy ∧
          stage f (e (.fill f)) (e (.pull f)) x.clock.copy) ∧
    ∀ a : Use, stage a.field (e (.put a)) (e (.slot a)) x.clock.finish

theorem journey {H : Checks p → (md0).source.g.E} {Y : Execution (Carrier md0 p) Nat}
    {T : Execution E0 Nat} (whole : Definite.Observations u fit h done p H Y)
    (ok : Consistent (cutP (WireBridge.code md0 p H) (cal0 k)) T) (x : Visit v d n) :
    Journey u fit h done p H k T x := by
  have packet0 := SourceVisit.packet whole.call.result.recorded x
  let mem (s : Direct.Stage) : Channel.Port v n := ⟨d,x,.data s⟩
  let work (f : F) : Channel.Port v n := ⟨d,x,.work f⟩
  exact ⟨legAt u fit h done whole ok (e:=(probe x p).val) rfl packet0.1,
    fun f => ⟨legAt u fit h done whole ok (Channel.Image.rd (mem (.rdma f))) (packet0.2.1 f).1,
      legAt u fit h done whole ok (Channel.Image.rd (work f)) (packet0.2.1 f).2⟩,
    fun a => legAt u fit h done whole ok (Channel.Image.rd (mem (.slot a))) (packet0.2.2 a)⟩

#assert_proof_axioms legAt
#assert_proof_axioms journey
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
