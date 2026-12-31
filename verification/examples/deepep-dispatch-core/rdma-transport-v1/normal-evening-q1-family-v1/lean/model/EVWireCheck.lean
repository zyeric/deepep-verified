import EVWireEdges

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (AtRead Birth Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open Pulse (Node Reads Writes)
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

structure ReadyOrigin (v : Pair.Trace B) (n : Nat) (c d : D) (s : S)
    (send j : Nat) : Prop where
  birth : Birth (v.channel c) send (.ready d s) 0 j
  unique : ∀ k, Birth (v.channel c) send (.ready d s) 0 k → k = j
  source : Pulse.source v (.get c (.ready d s) send 0) = .put c (.ready d s) j
  writer : Writes v n (.put c (.ready d s) j)
  value : Pulse.number v (.put c (.ready d s) j) = (v.channel c).values send (.ready d s) 0
  version : j = 0 ∨ ∃ k, j = k+1 ∧ k < send ∧ (v.offer k).channel = c ∧
    (Word.ready d s).value ((v.channel c).cut k) < (Word.ready d s).value ((v.channel c).cut j)

structure CheckWire (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (x : Checks p) (d c : D) (s : S) (r : R) (send land report : Nat) : Prop where
  landed : publish z p H (.inl (H x)) (.put c (.published d s) (land+1))
  reported : publish z p H (.inr x) (.put c (.report d r s) (report+1))
  submitted : observe z p H (.get c (.ready d s) send 0) (.inl (H x))
  ready : ∃ j, ReadyOrigin v n c d s send j

variable {x : Checks p} {d c : D} {s : S} {r : R}
    {q t send land i close report : Nat}
local notation "rel" => Join.guarded u h.cold p n
local notation "X" => Join.witness z p

theorem checkWireOfRecord (fixed0 : OnGraph z) (g : Recorded z p H Y)
    (rec0 : CheckRecord z p rel X H Y x d c s r q t send land i close report) :
    CheckWire z p H x d c s r send land report := by
  let native := v.channel c
  have path := rec0.actual.path
  obtain ⟨sendLand,landCheck,checkClose,closeReport,reportEnd⟩ := path.clocks
  have landEnd : land < n := by omega
  have sendEnd : send < n := Nat.lt_trans sendLand landEnd
  obtain ⟨_,window⟩ := maskTransit g.actual fixed0 g.binds g.run rec0
  have landWrite : Writes v n (.put c (.published d s) (land+1)) :=
    Pulse.signal_iff.mpr ⟨landEnd,Nat.lt_of_le_of_lt path.covers.1 path.covers.2⟩
  have reportWrite : Writes v n (.put c (.report d r s) (report+1)) :=
    Pulse.signal_iff.mpr ⟨reportEnd,Nat.lt_of_le_of_lt path.done.1 path.done.2⟩
  have limit : Extra.Fifo.submitted native d s (send+1) ≤ (B.slice c).total d s :=
    Nat.le_trans ((native.valid (send+1)).links d s).submitted
      ((native.valid (send+1)).links d s).readyBound
  have below : ((native.state send).wire d s).sent < (B.slice c).total d s :=
    Nat.lt_of_lt_of_le path.endpoint.1 limit
  have asked : AtRead native send (.ready d s) 0 := by
    rw [AtRead,path.submit,World.asks]
    exact ite_eq_left ⟨rfl,below⟩
  have get : Reads v n (.get c (.ready d s) send 0) := ⟨sendEnd,asked⟩
  obtain ⟨j,born,unique,version⟩ := h.words.lookup sendEnd asked
  have rf : Pulse.source v (.get c (.ready d s) send 0) = .put c (.ready d s) j :=
    Pulse.source_iff.mpr born
  have prior := Pulse.backed h.words get
  rw [rf] at prior
  refine ⟨⟨landWrite,(window.physical (land+1)).mpr (Nat.lt_succ_self _),
      .land rec0.key path.covers⟩,
    ⟨reportWrite,(window.inspected (report+1)).mpr (by omega),.report rec0.key path.done⟩,
    ⟨get,fun k live => Nat.succ_le_of_lt (Nat.lt_trans sendLand ((window.physical k).mp live)),
      .send rec0.key rec0.actual⟩,
    ⟨j,born,unique,rf,prior.1,born.value,?_⟩⟩
  rcases version with start | ⟨k,eq,early,ch,rise⟩
  · exact .inl start
  · exact .inr ⟨k,eq,early,ch,Nat.lt_of_lt_of_eq rise born.value.symm⟩

theorem checkWire (fixed0 : OnGraph z) (g : Recorded z p H Y) (x : Checks p) :
    ∃ d c s r q t send land i close report,
      CheckRecord z p rel X H Y x d c s r q t send land i close report ∧
      CheckWire z p H x d c s r send land report := by
  obtain ⟨d,c,s,r,q,t,send,land,i,close,report,rec0⟩ :=
    everyCheck g.actual fixed0 g.binds g.run x
  exact ⟨d,c,s,r,q,t,send,land,i,close,report,rec0,checkWireOfRecord fixed0 g rec0⟩

#assert_proof_axioms checkWireOfRecord
#assert_proof_axioms checkWire
#print axioms checkWireOfRecord
#print axioms checkWire
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
