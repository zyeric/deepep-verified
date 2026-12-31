import EVWireEdges

/-! Control words on the actual mixed carrier. A handoff includes
two concrete cross-order edges, typed RF, compatible synchronization,
and the resulting nonempty path. Every relation restricts at its own cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Program Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node Writes Reads)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

local notation "mp0" => _root_.W2.Mask.program
local notation "mx0" => _root_.W2.Mask.execution
variable {E A : Type} {P : Program E A Nat} {X : Execution E Nat}
    {a w r b : E} {value : Nat}

structure Passing (P : Program E A Nat) (X : Execution E Nat)
    (a w r b : E) (value : Nat) : Prop where
  sent : P.programOrder a w
  exactRead : EveningC.Read P X r w value
  release : P.release w
  acquire : P.acquire r
  scope : P.scopeCompatible w r
  used : P.programOrder r b
  into : X.cause a w
  out : X.cause r b
  path : X.cause a b

theorem Passing.trim (pass : Passing P X a w r b value)
    {s : E → Prop} (sa : s a) (sw : s w) (sr : s r) (sb : s b) :
    Passing (mp0 P s) (mx0 X s) a w r b value := by
  have cut := pass.exactRead
  exact ⟨⟨sa,sw,pass.sent⟩,
    ⟨_root_.W2.Mask.rd.mpr ⟨sr,cut.read⟩,_root_.W2.Mask.wr.mpr ⟨sw,cut.write⟩,
      cut.same,⟨sw,sr,cut.earlier⟩,cut.source,cut.loaded,cut.stored⟩,
    ⟨sw,pass.release⟩,⟨sr,pass.acquire⟩,⟨sw,sr,pass.scope⟩,⟨sr,sb,pass.used⟩,
    ⟨sa,sw,pass.into⟩,⟨sr,sb,pass.out⟩,⟨sa,sb,pass.path⟩⟩

section Trace
variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {a b : Carrier z p} {w r : Node}

local notation "prog" => code z p H
local notation "exec0" => run z p H Y
local notation "atK" => slice z p

theorem rawRead (read : Reads v n r) (rf : Pulse.source v r = w) (num : Pulse.number v r = value) :
    EveningC.Read prog exec0 (.inr r) (.inr w) value := by
  obtain ⟨put,same,ev,_⟩ := Pulse.backed h.words read
  rw [rf] at put same ev
  refine ⟨Pulse.rd.mpr read,Pulse.wr.mpr put,?_,?_,?_,num,ev.symm.trans num⟩
  · exact congrArg Sum.inr same
  · exact Fuse.Path.one (show (Pulse.run v n).cause w r from ⟨read,rf⟩)
  · exact congrArg Sum.inr rf

theorem rawRead_iff :
    EveningC.Read prog exec0 (.inr r) (.inr w) value ↔
      Reads v n r ∧ Pulse.source v r = w ∧ Pulse.number v r = value :=
  ⟨fun x => ⟨Pulse.rd.mp x.read,Sum.inr.inj x.source,x.loaded⟩,
    fun x => rawRead x.1 x.2.1 x.2.2⟩

theorem rawReadAt_iff :
    EveningC.Read (mp0 prog (atK k)) (mx0 exec0 (atK k)) (.inr r) (.inr w) value ↔
      Pulse.clock r ≤ k ∧ Reads v n r ∧ Pulse.source v r = w ∧ Pulse.number v r = value := by
  constructor
  · intro x
    obtain ⟨live,read⟩ := _root_.W2.Mask.rd.mp x.read
    exact ⟨(show Pulse.live v n k r from live).1,Pulse.rd.mp read,Sum.inr.inj x.source,x.loaded⟩
  rintro ⟨le,read,rf,num⟩
  have hit : Pulse.live v n k r := ⟨le,.inr read⟩
  have wr := Pulse.atCut h.words k r hit (Pulse.rd.mpr read)
  change Pulse.live v n k (Pulse.source v r) at wr
  rw [rf] at wr
  have full := rawRead (H := H) (Y := Y) read rf num
  exact ⟨_root_.W2.Mask.rd.mpr ⟨hit,full.read⟩,_root_.W2.Mask.wr.mpr ⟨wr,full.write⟩,
    full.same,⟨wr,hit,full.earlier⟩,full.source,full.loaded,full.stored⟩

/-- A control RF cannot come from the data summand, even if the
numerical values coincide. Its actual origin is unique. -/
theorem rawOrigin {i c word lane} (read : Reads v n (.get c word i lane)) :
    ∃ j, EveningC.Read prog exec0 (.inr (.get c word i lane)) (.inr (.put c word j))
      ((v.channel c).values i word lane) ∧ ∀ m,
        EveningC.Read prog exec0 (.inr (.get c word i lane)) (.inr (.put c word m))
          ((v.channel c).values i word lane) → m = j := by
  obtain ⟨j,birth⟩ := (h.words c i read.1 word lane read.2).birth
  refine ⟨j,rawRead read (Pulse.source_iff.mpr birth) rfl,?_⟩
  intro m candidate
  exact (Pulse.source_iff.mp (rawRead_iff.mp candidate).2.1).unique birth

structure Relay (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (a : Carrier z p) (w r : Node) (b : Carrier z p)
    (value : Nat) : Prop where
  here : Passing (code z p H) (run z p H Y) (.inl a) (.inr w) (.inr r) (.inl b) value
  before : Pulse.clock w < Pulse.clock r
  sends : ∀ k, (mp0 (code z p H) (slice z p k)).programOrder (.inl a) (.inr w) ↔
    Pulse.clock w ≤ k
  signal : ∀ k, EveningC.Read (mp0 (code z p H) (slice z p k))
    (mx0 (run z p H Y) (slice z p k)) (.inr r) (.inr w) value ↔ Pulse.clock r ≤ k
  through : ∀ k, Passing (mp0 (code z p H) (slice z p k)) (mx0 (run z p H Y) (slice z p k))
    (.inl a) (.inr w) (.inr r) (.inl b) value ↔ Live z p k b

theorem relay (fixed0 : OnGraph z) (pub : publish z p H a w)
    (rf : Pulse.source v r = w) (obs : observe z p H r b) (num : Pulse.number v r = value) :
    Relay z p H Y a w r b value := by
  have info := Pulse.backed h.words obs.1
  rw [rf] at info
  have exactRead := rawRead (H := H) (Y := Y) obs.1 rf num
  have head : (exec0).cause (.inl a) (.inr w) := Fuse.Path.one pub
  have tail : (exec0).cause (.inr r) (.inl b) := Fuse.Path.one obs
  have full : Passing prog exec0 (.inl a) (.inr w) (.inr r) (.inl b) value :=
    ⟨pub,exactRead,pub.1,obs.1,info.2.1,obs,head,tail,
      Fuse.Path.next (Fuse.Path.chain head exactRead.earlier) obs⟩
  have start := (occurs fixed0 pub).2
  refine ⟨full,info.2.2.2,?_,?_,?_⟩
  · intro i
    exact ⟨fun po => (show Pulse.live v n i w from po.2.1).1,
      fun le => ⟨start i ⟨le,.inl pub.1⟩,⟨le,.inl pub.1⟩,pub⟩⟩
  · intro i
    rw [rawReadAt_iff]
    exact ⟨And.left,fun le => ⟨le,obs.1,rf,num⟩⟩
  · intro i
    refine ⟨fun pass => pass.used.2.1,?_⟩
    intro live
    have see := (used obs).2 i live
    have put : Pulse.live v n i w :=
      ⟨Nat.le_trans (Nat.le_of_lt info.2.2.2) see.1,.inl pub.1⟩
    exact full.trim (start i put) put see live
end Trace

#assert_proof_axioms Passing.trim
#assert_proof_axioms rawRead
#assert_proof_axioms rawRead_iff
#assert_proof_axioms rawReadAt_iff
#assert_proof_axioms rawOrigin
#assert_proof_axioms relay
#print axioms relay
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
