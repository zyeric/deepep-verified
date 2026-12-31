import AMJoinObstruction

/-! The original execution itself can also be restricted
by Seen. These cuts are synchronized to the actual image and can
differ from byCut. No value of an inactive read is interpreted. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution


local notation "atK" => Seen z p k

theorem seenBack (fixed0 : OnGraph z) (run : Running z p R X) (k : Nat) :
    Backed orig X (Seen z p k) := by
  obtain ⟨F,binds,_⟩ := bind fixed0 p
  rintro i ⟨a,hit,live⟩ rd
  obtain ⟨_,src⟩ := reads binds run hit rd
  exact ⟨_,src,backs fixed0 binds run k a live ((label R F hit).symm.trans rd)⟩

theorem seenValid (fixed0 : OnGraph z) (run : Running z p R X) (k : Nat) :
    Consistent (maskP orig (Seen z p k)) (maskX X (Seen z p k)) :=
  (exactRestriction run.exactRun.full.valid).mpr (seenBack fixed0 run k)

theorem seenActive (fixed0 : OnGraph z) (i : Event p) (k : Nat) :
    Seen z p k i → active sch i :=
  fun ⟨a,m,_⟩ => (domain fixed0 i).mp ⟨a,m⟩

theorem seenFull (fixed0 : OnGraph z) (le : n ≤ k) :
    Seen z p k = active sch := by
  funext i
  apply propext
  refine ⟨seenActive fixed0 i k,?_⟩
  intro used
  obtain ⟨a,m⟩ := (domain fixed0 i).mpr used
  exact ⟨a,m,(full_iff fixed0 p k).mpr le a⟩

theorem seenPast_iff (fixed0 : OnGraph z) :
    (∀ k, Past (maskX X (active sch)) (Seen z p k)) ↔ Closed z p X := by
  constructor
  · exact fun down k i j used cause live =>
      down k i j ⟨used,seenActive fixed0 j k live,cause⟩ live
  exact fun closed k i j edge => closed k i j edge.1 edge.2.2

structure Synchronized (z : Supplied u fit h done) (p : Posting v)
    (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop where
  atCut : ∀ k,
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    let P := ordered (EveningC.SerialCut.program s) R
    let A := Seen z p k
    Backed P X A ∧ Consistent (maskP P A) (maskX X A) ∧
    (∀ i, s.access i = .read →
      (EveningC.Read (maskP P A) (maskX X A) i (X.readsFrom i) (X.readValue i) ↔ A i)) ∧
    (∀ i, A i → byCut (raw u.bytes h.cold p Issue.start) k i) ∧
      ∀ l, k ≤ l →
        let B := Seen z p l
        maskP (maskP P B) A = maskP P A ∧ maskX (maskX X B) A = maskX X A
  atEnd : ∀ k, n ≤ k → Seen z p k = active (_root_.W2.Stream.trace u.bytes h.cold p)
  past : (∀ k, Past (maskX X (active (_root_.W2.Stream.trace u.bytes h.cold p))) (Seen z p k)) ↔
    Closed z p X

theorem synchronize (fixed0 : OnGraph z) (run : Running z p R X) :
    Synchronized z p R X := by
  refine ⟨?_,fun _ => seenFull fixed0,seenPast_iff fixed0⟩
  intro k s P A
  have ok := seenValid fixed0 run k
  refine ⟨seenBack fixed0 run k,ok,?_,fun _ => occurred fixed0,?_⟩
  · intro i rd
    have old := run.exactRun.full.reads i rd
    have prior : X.cause (X.readsFrom i) i := by rw [old.source]; exact old.earlier
    exact retained_iff ok (EveningC.readOf run.exactRun.full.valid rd prior rfl rfl)
  intro l le
  apply _root_.W2.Mask.nested
  rintro _ ⟨a,m,live⟩
  exact ⟨a,m,grows fixed0 le a live⟩

#assert_proof_axioms seenBack
#assert_proof_axioms seenValid
#assert_proof_axioms seenActive
#assert_proof_axioms seenFull
#assert_proof_axioms seenPast_iff
#assert_proof_axioms synchronize
#print axioms synchronize
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
