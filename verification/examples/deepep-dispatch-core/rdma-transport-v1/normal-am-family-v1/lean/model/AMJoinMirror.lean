import AMJoinCommon

/-! Preserve the whole causal order, values, RF, writer
identity and coherence across postings. The logical restriction uses
Seen, the actual gate of the corresponding physical operation. -/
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

variable {q : Posting v} {m r : Event q} {e f : Carrier z q}
    {H : Checks q → z.source.g.E} {Y : Execution (Carrier z q) Nat}
    {A : Event q → Event q → Prop} {T : Execution (Event q) Nat}
local notation "later0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "new0" => added z q A H
local notation "shows" => Represents z q

structure Mirror (z : Supplied u fit h done) (q : Posting v) (A : Event q → Event q → Prop)
    (H : Checks q → z.source.g.E) (Y : Execution (Carrier z q) Nat)
    (p : Posting v) (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop where
  original : Running z p R X
  exactOrder : AllOrder z q Y X
  cuts : AllCuts z q Y X
  labels : ∀ i : Event p, ∀ e, Represents z q i e →
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    let P := added z q A H
    s.access i = P.access e ∧ (s.access i = .write → s.value i = P.writeValue e) ∧
      ∀ k, Seen z p k i ↔ Live z q k e
  reads : ∀ i : Event p, ∀ e, Represents z q i e →
    (_root_.W2.Stream.trace u.bytes h.cold p).access i = .read →
    let w := Y.readsFrom e
    let P := added z q A H
    Represents z q (X.readsFrom i) w ∧ EveningC.Read P Y e w (X.readValue i) ∧
    ∀ k, EveningC.Read (maskP P (Live z q k)) (maskX Y (Live z q k)) e w (X.readValue i) ↔
      Seen z p k i
  pairs : ∀ i j : Event p, ∀ e f, Represents z q i e → Represents z q j f →
    let P := added z q A H
    let s := _root_.W2.Stream.trace u.bytes h.cold p
    (i = j ↔ e = f) ∧ (s.addr i = s.addr j ↔ P.address e = P.address f) ∧
    (X.coherence i j ↔ Y.coherence e f) ∧
    ∀ k, (maskX X (Seen z p k)).coherence i j ↔ (maskX Y (Live z q k)).coherence e f

theorem mirror_iff (fixed0 : OnGraph z) (binds : Bound z q H)
    (anchor : Running z q A T) (joint : Whole z q A T H Y) (run : Running z p R X) :
    Mirror z q A H Y p R X ↔ Aligned u h.cold X T := by
  refine ⟨fun ok => (anchor_iff fixed0 joint).mp ok.exactOrder,fun aligned => ?_⟩
  have ord := (anchor_iff fixed0 joint).mpr aligned
  have labs (i : Event p) (e : Carrier z q) (a : shows i e) :
      (sch).access i = (new0).access e ∧
      ((sch).access i = .write → (sch).value i = (new0).writeValue e) ∧
      ∀ k, Seen z p k i ↔ Live z q k e := by
    refine ⟨?_,?_,gate fixed0 a⟩
    · obtain ⟨m,l,b⟩ := a
      exact (l.access u h.cold done).trans (label A H b)
    obtain ⟨m,l,b⟩ := a
    intro wr
    have typed0 := (l.access u h.cold done).symm.trans wr
    obtain ⟨_,_,_,val⟩ := writes H anchor b typed0
    exact (l.payload u h.cold done).trans val
  refine ⟨run,ord,(atAll_iff fixed0).mpr ord,labs,?_,?_⟩
  · intro i e a rd w P
    obtain ⟨num,src⟩ := moveData run anchor joint a rd
    have old := run.exactRun.full.reads i rd
    have prior : X.cause (X.readsFrom i) i := by rw [old.source]; exact old.earlier
    have earlier := (ord _ _ _ _ src a).mp prior
    have hit : EveningC.Read P Y e w (X.readValue i) :=
      EveningC.readOf joint.valid ((labs i e a).1.symm.trans rd) earlier rfl num.symm
    exact ⟨src,hit,fun k => (retained_iff (joint.restriction k) hit).trans (gate fixed0 a k).symm⟩
  intro i j e f x y P s
  refine ⟨sameEvent fixed0 x y,?_,?_⟩
  · obtain ⟨m,l,a⟩ := x
    obtain ⟨r,w,b⟩ := y
    change (sch).addr i = (sch).addr j ↔ _
    rw [l.location u h.cold done,w.location u h.cold done]
    exact sameAddress binds anchor a b
  have co : X.coherence i j ↔ Y.coherence e f := by
    obtain ⟨m,l,a⟩ := x
    obtain ⟨r,w,b⟩ := y
    have same := l.coherence w u h.cold done
    rw [← run.exactRun.full.coherence,← anchor.exactRun.full.coherence] at same
    exact same.trans (joint.co m r e f a b)
  exact ⟨co,fun k => and_congr (gate fixed0 x k) (and_congr (gate fixed0 y k) co)⟩

#assert_proof_axioms mirror_iff
#print axioms mirror_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
