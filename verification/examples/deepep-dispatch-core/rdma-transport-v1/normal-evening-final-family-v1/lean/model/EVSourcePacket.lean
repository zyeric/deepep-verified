import EVSourceVisit

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceVisit
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

variable {d : D}
open CommVerify.DeepEP.Normal (F Use)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph

/-- Byte observations at a live word, preserving the concrete source,
    name and provider generation of the very same row. -/
def BytesAt (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d n) (f : F) (key : Channel.Key)
    (writer reader : Carrier z p) (whenRead : Nat) :=
  let P := added z p (Join.guarded u h.cold p n) H
  let value := (u.bytes d).wire x.row f
  let bytes := EveningC.Fields.packet (u.bytes d) x.row
  P.address reader = key.provider z.source ∧ P.address writer = key.provider z.source ∧
    EveningC.Read P Y reader writer value ∧
    (∀ k, EveningC.Read (_root_.W2.Mask.program P (Live z p k))
      (_root_.W2.Mask.execution Y (Live z p k)) reader writer value ↔ whenRead < k) ∧
    ∀ i : Fin 4,
      let b := EveningC.Fields.byte f i
      b.val < 1576 ∧ Nvl.Pack.octet (P.writeValue writer) i.val = bytes b ∧
        Nvl.Pack.octet (Y.readValue reader) i.val = bytes b

theorem values (g : Join.Recorded z p H Y) (x : Visit v d n) (f : F) (key : Channel.Key)
    {writer reader : Carrier z p} {whenRead : Nat}
    (read : EveningC.Read code0 Y reader writer ((u.bytes d).wire x.row f))
    (addr : (code0).address writer = key.provider z.source)
    (time : ∀ k, Live z p k reader ↔ whenRead < k) :
    BytesAt z p H Y x f key writer reader whenRead := by
  exact ⟨read.same.symm.trans addr,addr,read,
    fun k => (retained_iff (g.actual.restriction k) read).trans (time k),
    fun i => ⟨EveningC.Fields.useful f i,EveningC.Fields.wireByte read.stored i,
      EveningC.Fields.wireByte read.loaded i⟩⟩

def Packet (z : Supplied u fit h done) (p : Posting v) (H : Checks p → z.source.g.E)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d n) :=
  let hit := BytesAt z p H Y x
  let N := node z p x
  let c := x.row.item.point.channel
  let r := x.row.r
  let rdma := Channel.Key.rdma d c x.row.item.source (x.row.item.ticket % 4)
  let nvl := Channel.Key.nvl d c r (x.row.item.point.index % 4)
  hit .mask (rdma .mask) (N (.landing .mask)) (.inr (probe x p)) x.clock.inspect ∧
    (∀ f, hit f (rdma f) (N (.landing f)) (N (.load f)) x.clock.copy ∧
      hit f (.buffer d c r f) (N (.fill f)) (N (.pull f)) x.clock.copy) ∧
    ∀ t : Use, hit t.field (nvl t.field) (N (.put t)) (N (.slot t)) x.clock.finish

theorem packet (g : Join.Recorded z p H Y) (x : Visit v d n) : Packet z p H Y x := by
  have life := g.visits d x
  refine ⟨?_,fun f => ⟨?_,?_⟩,fun t => ?_⟩
  · obtain ⟨eq,early,late,_⟩ := life.reads
    have val : Y.readValue (.inr (probe x p)) = (u.bytes d).wire x.row .mask :=
      late.loaded.symm.trans (deviceRead g.actual (readDevice x (.rdma .mask) z.source)).loaded
    rw [eq,val] at early
    exact values g x .mask (x.name (.rdma .mask)) early (x.plane z.source (.rdma .mask))
      (instant x z p)
  · exact values g x f (x.name (.rdma f)) (deviceRead g.actual (readDevice x (.rdma f) z.source))
      (x.plane z.source (.rdma f)) (life.dates (.load f))
  · let a : Channel.Port v n := ⟨d,x,.work f⟩
    exact values g x f a.name (deviceRead g.actual (a.physical z.source).1)
      (a.physical z.source).2 (life.dates (.pull f))
  · exact values g x t.field (x.name (.slot t))
      (deviceRead g.actual (readDevice x (.slot t) z.source))
      (x.plane z.source (.slot t)) (life.dates (.slot t))

#assert_proof_axioms values
#assert_proof_axioms packet
#print axioms packet
end SourceVisit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
