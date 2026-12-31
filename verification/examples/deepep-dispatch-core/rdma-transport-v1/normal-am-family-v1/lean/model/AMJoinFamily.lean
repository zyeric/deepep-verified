import AMJoinMirror

/-! A fixed anchor, arbitrary postings, arbitrary requested
families. One joint execution is chosen outside all requests. Every
member retains its own Running contract, and every causal edge is
reflected on every synchronized cut. -/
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

abbrev Requests (v : Pair.Trace B) :=
  ∀ p : Posting v, (Event p → Event p → Prop) → Execution (Event p) Nat → Prop

def ServesAll (z : Supplied u fit h done) (q : Posting v)
    (A : Event q → Event q → Prop) (T : Execution (Event q) Nat) (H : Checks q → z.source.g.E)
    (D : Requests v) :=
  ∃ Y, Whole z q A T H Y ∧ (∀ k, Past Y (Live z q k)) ∧
    ∀ p R X, D p R X → Mirror z q A H Y p R X

theorem family_iff (fixed0 : OnGraph z) (binds : Bound z q H)
    (anchor : Running z q A T) (D : Requests v) :
    ServesAll z q A T H D ↔ Realizes z q z.source.g.x.cause T ∧ Closed z q T ∧
      ∀ p R X, D p R X → Running z p R X ∧ Aligned u h.cold X T := by
  constructor
  · rintro ⟨Y,good,past,all⟩
    obtain ⟨agree,down⟩ := (closed_iff fixed0 binds anchor).mp ⟨Y,good,past⟩
    exact ⟨agree,down,fun p R X mem => ⟨(all p R X mem).original,
      (anchor_iff fixed0 good).mp (all p R X mem).exactOrder⟩⟩
  rintro ⟨agree,down,law⟩
  obtain ⟨Y,good,past⟩ := (closed_iff fixed0 binds anchor).mpr ⟨agree,down⟩
  exact ⟨Y,good,past,fun p R X mem =>
    (mirror_iff fixed0 binds anchor good (law p R X mem).1).mpr (law p R X mem).2⟩

theorem any_iff (fixed0 : OnGraph z) (binds : Bound z q H)
    (anchor : Running z q A T) (joint : Whole z q A T H Y) (D : Requests v) :
    (∀ p R X, D p R X → Mirror z q A H Y p R X) ↔
      ∀ p R X, D p R X → Running z p R X ∧ Aligned u h.cold X T := by
  constructor
  · intro all p R X mem
    exact ⟨(all p R X mem).original,(anchor_iff fixed0 joint).mp (all p R X mem).exactOrder⟩
  exact fun law p R X mem =>
    (mirror_iff fixed0 binds anchor joint (law p R X mem).1).mpr (law p R X mem).2

def SameActive (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    {p : Posting v} (X T : Execution (Event p) Nat) :=
  let s := _root_.W2.Stream.trace u.bytes cold p
  ∀ i j, active s i → active s j → (X.cause i j ↔ T.cause i j)

theorem aligned_iff (z : Supplied u fit h done) (q : Posting v) :
    Aligned u h.cold X (witness z q) ↔ SameActive u h.cold X (witness z p) := by
  constructor
  · intro eq i j ai aj
    obtain ⟨m,l⟩ := Shift.total h.cold done q i
    obtain ⟨r,w⟩ := Shift.total h.cold done q j
    exact (eq i j m r l w ai aj).trans (witnessMove l w z).symm
  exact fun eq i j _ _ l w ai aj => (eq i j ai aj).trans (witnessMove l w z)

theorem maximal (fixed0 : OnGraph z) (un : Unified z q H Y) (D : Requests v) :
    (∀ p R X, D p R X → Mirror z q (guarded u h.cold q n) H Y p R X) ↔
      ∀ p R X, D p R X → Running z p R X ∧ SameActive u h.cold X (witness z p) := by
  rw [any_iff fixed0 un.binds un.run un.actual D]
  exact ⟨fun eq p R X mem => ⟨(eq p R X mem).1,(aligned_iff z q).mp (eq p R X mem).2⟩,
    fun eq p R X mem => ⟨(eq p R X mem).1,(aligned_iff z q).mpr (eq p R X mem).2⟩⟩

#assert_proof_axioms family_iff
#assert_proof_axioms any_iff
#assert_proof_axioms aligned_iff
#assert_proof_axioms maximal
#print axioms maximal
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
