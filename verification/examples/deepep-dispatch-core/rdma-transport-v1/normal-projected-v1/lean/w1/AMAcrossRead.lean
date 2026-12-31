import AMAcrossDomain

/-! Actual RF into every retained read, including metadata-only
inspections. In the device cut the writer is present unconditionally.
A represented reader supplies a device Read precisely when ready. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Event Posting byCut prefixAt)
open Q1.Progress.Evening (Provider)
open Entrance
open Cross (Match)
set_option maxRecDepth 65536
set_option maxHeartbeats 22500000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i : Event p} {j : Event q} {e : z.source.g.E}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes h.cold q

theorem Lift.numbers (pair : Lift z n cold X Y) (a : Projects z cold n q i e) :
    ((program old).access i = .read → X.readValue i = z.source.g.x.readValue e ∧
      Projects z cold n q (X.readsFrom i) (z.source.g.x.readsFrom e)) ∧
    ((program old).access i = .write → (program old).writeValue i = z.source.g.p.writeValue e) := by
  obtain ⟨j,hit,im⟩ := a
  have words := Channel.numbers pair.run im
  refine ⟨?_,fun wr => hit.payload.trans (words.2 (hit.access.symm.trans wr))⟩
  intro rd
  obtain ⟨src,value⟩ := pair.original.reads i j hit (_root_.W2.Mask.rd.mpr ⟨hit.left,rd⟩)
  obtain ⟨data,writer⟩ := words.1 (hit.access.symm.trans rd)
  exact ⟨value.trans data,_,src,writer⟩

theorem Lift.logicalRead (pair : Lift z n cold X Y) (hit : Match u cold h.cold n i j)
    (rd : (prefixAt u.bytes cold p k).access i = .read) :
    Read (prefixAt u.bytes cold p k) (maskX X (byCut old k)) i (X.readsFrom i) (X.readValue i) := by
  obtain ⟨live,typed⟩ := _root_.W2.Mask.rd.mp rd
  have other : (new).access j = .read := hit.access.symm.trans typed
  obtain ⟨src,data⟩ := pair.original.reads i j hit (_root_.W2.Mask.rd.mpr ⟨hit.left,typed⟩)
  have before := (src.stamp k).mpr (pair.run.backed k j ((hit.stamp k).mp live) other)
  have edge : Y.cause (Y.readsFrom j) j := by
    have word := pair.run.reads j other
    rw [word.source]
    exact word.earlier
  have rel := pair.original.relations _ _ _ _ src hit
  exact ⟨rd,_root_.W2.Mask.wr.mpr ⟨before,src.access.trans (pair.run.valid.rfIsWrite other)⟩,
    (src.alias hit).mpr (pair.run.valid.rfSameAddress other),
    ⟨before,live,rel.2.1.mpr edge⟩,rfl,rfl,
    src.payload.trans ((pair.run.valid.valueAgreement other).symm.trans data.symm)⟩

def ReadFacts (z : Supplied u fit h done) (cold : v.state 0 = Pair.initial B)
    (n : Nat) (q : Posting w) (X : Execution (Event p) Nat) (k : Nat) (i : Event p) :=
  let window := byCut (_root_.W2.Stream.trace u.bytes cold p) k
  let live := W2.Full.prefixAt z k
  let P := maskP z.source.g.p live
  let D := maskX z.source.g.x live
  Read (prefixAt u.bytes cold p k) (maskX X window) i (X.readsFrom i) (X.readValue i) ∧
  ∃ store, Projects z cold n q (X.readsFrom i) store ∧
    (∀ s, Projects z cold n q (X.readsFrom i) s → s = store) ∧
    P.access store = .write ∧ P.writeValue store = X.readValue i ∧
    ((Channel.Inspects i ∧ ¬ ∃ e, Projects z cold n q i e) ∨
      ∃ a : Channel.Port w m, Match u cold h.cold n i (a.rd q) ∧ a.write z.source = store ∧
        (live (a.read z.source) ↔ a.ready k) ∧
        (Read P D (a.read z.source) store (X.readValue i) ↔ a.ready k))

theorem Lift.covered (pair : Lift z n cold X Y) (fixed0 : OnGraph z) (le : k ≤ n)
    (rd : (prefixAt u.bytes cold p k).access i = .read) : ReadFacts z cold n q X k i := by
  obtain ⟨live,typed⟩ := _root_.W2.Mask.rd.mp rd
  have inside : byCut old n i := ⟨live.1,Nat.lt_of_lt_of_le live.2 (Nat.mul_le_mul_left 2 le)⟩
  obtain ⟨j,hit⟩ := pair.original.forward i inside
  have other : (new).access j = .read := hit.access.symm.trans typed
  obtain ⟨src,data⟩ := pair.original.reads i j hit (_root_.W2.Mask.rd.mpr ⟨inside,typed⟩)
  obtain ⟨store,writer,_,wr,value,choice⟩ :=
    Channel.origin (tick := q.tick) fixed0.base.endpoint fixed0.host (fixed0.images q)
      pair.run ((hit.stamp k).mp live) other
  have project : Projects z cold n q (X.readsFrom i) store := ⟨_,src,writer⟩
  refine ⟨pair.logicalRead hit rd,store,project,
    fun _ b => (b.injective project fixed0).mp rfl,wr,value.trans data.symm,?_⟩
  rcases choice with ⟨check,_⟩|⟨a,eq,key,gate,get⟩
  · have seen := inspectAcross hit.swap check
    exact .inl ⟨seen,fun any => ((pair.domain fixed0 i).mp any).2 seen⟩
  refine .inr ⟨a,?_,key,gate,fun read => gate.mp (_root_.W2.Mask.rd.mp read.read).1,?_⟩
  · rw [eq]
    exact hit
  intro ready
  rw [data]
  exact get ready

#assert_proof_axioms Lift.numbers
#assert_proof_axioms Lift.logicalRead
#assert_proof_axioms Lift.covered
#print axioms Lift.numbers
#print axioms Lift.covered
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
