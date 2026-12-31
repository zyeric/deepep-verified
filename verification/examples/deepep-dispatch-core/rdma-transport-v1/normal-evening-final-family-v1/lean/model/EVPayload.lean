import EVOutcome
import EVSourcePacket

/-! From a byte offset, invert the unique field and octet and recover
the three actual data reads. The output is computed from the joined
slot and tile operands. Padding is outside the word observation domain. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

open CommVerify.DeepEP.Normal (Use Q XWord)
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
open SourceVisit
variable (x : Visit v d m)

def readerOf : F → Use
  | .x w => .x w
  | .domain => .domain 0
  | .mask => .mask 0
  | .idx a => .idx a
  | .weight a => .weight a

theorem readerField (f : F) : (readerOf f).field = f := by cases f <;> rfl

def octet {E : Type} (Y : Execution E Nat) (e : E) (i : Fin 4) :=
  Nvl.Pack.octet (Y.readValue e) i.val

def BytePath (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x : Visit v d m) (b : CommVerify.DeepEP.Normal.Chain.ByteIx) :=
  let a := EveningC.Fields.packet (u.bytes d) x.row b
  let e := node z p x
  ∃ f i, b = EveningC.Fields.byte f i ∧
    (∀ g j, b = EveningC.Fields.byte g j → f = g ∧ i = j) ∧
    octet Y (e (.load f)) i = a ∧ octet Y (e (.pull f)) i = a ∧
    (∃ t : Use, t.field = f ∧ octet Y (e (.slot t)) i = a) ∧
    (∀ t : Use, t.field = f → octet Y (e (.slot t)) i = a) ∧
    SourceVisit.Packet z p H Y x

theorem bytePath (g : Join.Recorded z p H Y) (b : CommVerify.DeepEP.Normal.Chain.ByteIx) :
    BytePath z p H Y x b ↔ b.val < 1576 := by
  constructor
  · rintro ⟨f,i,eq,_⟩
    exact (EveningC.Fields.covered b).mp ⟨f,i,eq⟩
  intro useful
  obtain ⟨f,i,rfl⟩ := (EveningC.Fields.covered b).mpr useful
  have words := SourceVisit.packet g x
  have all (t : Use) (part : t.field = f) :
      octet Y (node z p x (.slot t)) i =
        EveningC.Fields.packet (u.bytes d) x.row (EveningC.Fields.byte f i) := by
    rw [← part]
    exact ((words.2.2 t).2.2.2.2 i).2.2
  exact ⟨f,i,rfl,fun _ _ eq => EveningC.Fields.injective eq,
    ((words.2.1 f).1.2.2.2.2 i).2.2,((words.2.1 f).2.2.2.2.2 i).2.2,
    ⟨readerOf f,readerField f,all _ (readerField f)⟩,all,words⟩

def reconstruct (z : Supplied u fit h done) (p : Posting v)
    (Y : Execution (Carrier z p) Nat) (x : Visit v d m) (f : F) :=
  let e := node z p x
  Q.compute ((u.bytes d).input x.row.r)
    (fun t => Nvl.decode (octet Y (e (.slot t))))
    (fun w => Y.readValue (e (.tile w))) f

theorem rebuilt (g : Join.Recorded z p H Y) (f : F) :
    reconstruct z p Y x f = resultWord u x f := by
  have words := SourceVisit.packet g x
  let frame := fun t => octet Y (node z p x (.slot t))
  have bytes (a : Use) (b : Fin 4) : frame a b =
      EveningC.Fields.packet (u.bytes d) x.row (EveningC.Fields.byte a.field b) :=
    ((words.2.2 a).2.2.2.2 b).2.2
  refine Eq.trans (b := (u.bytes d).value x.row f) ?_
    (fromInput u d x.row.r (originKey x).1 (originKey x).2 f)
  refine EveningC.Fields.fromOperandBytes (u.bytes d) x.row (raw := frame) (f := f)
    (slot := fun t => Nvl.decode (frame t))
    (tile := fun w => Y.readValue (node z p x (.tile w))) ?_ ?_ ?_
  · exact fun a _ => bytes a
  · exact fun _ _ => rfl
  intro w _
  have tile := (Join.deviceRead g.actual (Channel.readDevice x (.tile w) z.source)).loaded
  exact tile.trans (EveningC.Fields.decoded (f := .x w) (bytes (.x w))).symm

structure Carried (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x : Visit v d m) : Prop extends VisitWait z p H Y x where
  actions : SourceVisit.Actions z p H Y x
  words : SourceVisit.Packet z p H Y x
  bytes : ∀ b, BytePath z p H Y x b ↔ b.val < 1576
  result : ∀ f,
    let a := reconstruct z p Y x f
    let out := emitter z p x f
    let P := added z p (Join.guarded u h.cold p m) H
    a = resultWord u x f ∧ P.writeValue out = a ∧
    Lookup.answer z.observers d x.row.r (originKey x).1 (originKey x).2 f = some a ∧
    ∀ k,
      let L := Live z p k
      let Q0 := _root_.W2.Mask.program P L
      let X0 := _root_.W2.Mask.execution Y L
      (EveningC.Read Q0 X0 (.inl (DHost.sample (z.observers.host d) x.row f)) out a ↔ m ≤ k) ∧
      (EveningC.Read Q0 X0 (.inl (queueRead z x.row f)) out a ↔ m ≤ k)

theorem carried (g : Resolved z p H Y) : Carried z p H Y x := by
  have yes := g.copied d x
  refine ⟨yes,actions g.strength.fixed g.recorded x,packet g.recorded x,bytePath x g.recorded,?_⟩
  intro f value out P
  have a : value = resultWord u x f := rebuilt x g.recorded f
  have hit := yes.row.fields f
  refine ⟨a,hit.value.trans a.symm,hit.answer.trans (congrArg some a.symm),?_⟩
  intro k
  have gate := hit.readback k out value
  exact ⟨gate.1.trans ⟨And.left,fun le => ⟨le,rfl,a⟩⟩,
         gate.2.trans ⟨And.left,fun le => ⟨le,rfl,a⟩⟩⟩

#assert_proof_axioms readerField
#assert_proof_axioms bytePath
#assert_proof_axioms rebuilt
#assert_proof_axioms carried
#print axioms carried
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
