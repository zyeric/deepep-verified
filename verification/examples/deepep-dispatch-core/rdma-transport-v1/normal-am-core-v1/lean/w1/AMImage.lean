import AMGated
import AMReadIdentity

/-! One event map independent of X and of cut k. Its range is exactly
the indicated provider accesses, not the entire device graph. In
particular the output reader is the separate host sample. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting Event active)
open EveningC.SerialCut (program)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {s : Source v n u}
    {cold : v.state 0 = Pair.initial B} {p : Posting v}

inductive Image (p : Posting v) (s : Source v n u) : Event p → s.g.E → Prop
  | rd (a : Port v n) : Image p s (a.rd p) (a.read s)
  | wr (a : Port v n) : Image p s (a.wr p) (a.write s)

def Marked (s : Source v n u) (f : s.g.E) :=
  ∃ a : Port v n, a.read s = f ∨ a.write s = f

local notation "base" => _root_.W2.Stream.trace u.bytes cold p

theorem canonicalCompare (cold : v.state 0 = Pair.initial B) (p : Posting v)
    (sep : Separates s) (a b : Port v n) :
    Port.Compare a b cold s (FieldOrder.steps u cold p)
      (least (_root_.W2.Stream.trace u.bytes cold p) (FieldOrder.steps u cold p)) :=
  Port.fieldProject a b (FieldOrder.self u cold p) (FieldOrder.canonical u cold p).1.valid sep

theorem sameStore (cold : v.state 0 = Pair.initial B) (p : Posting v)
    (sep : Separates s) (a b : Port v n) :
    a.wr p = b.wr p ↔ a.write s = b.write s := by
  have c := canonicalCompare cold p sep a b
  exact c.1.writer.trans c.2.writer.symm

theorem typed (cold : v.state 0 = Pair.initial B) {i : Event p} {e : s.g.E}
    (m : Image p s i e) :
    (_root_.W2.Stream.trace u.bytes cold p).access i = s.g.p.access e ∧
    s.g.p.access e ≠ .other := by
  have run := (FieldOrder.canonical u cold p).1
  cases m with
  | rd a =>
    have ph := (a.physical s).1.read
    exact ⟨(a.logical run).1.read.trans ph.symm,by rw [ph]; decide⟩
  | wr a =>
    have ph := (a.physical s).1.write
    exact ⟨(a.logical run).1.write.trans ph.symm,by rw [ph]; decide⟩

theorem noMix (s : Source v n u) (a b : Port v n) : a.read s ≠ b.write s := by
  intro eq
  have hit := (a.physical s).1.read
  rw [eq,(b.physical s).1.write] at hit
  contradiction

theorem apart (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (a b : Port v n) : a.rd p ≠ b.wr p := by
  intro eq
  have run := (FieldOrder.canonical u cold p).1
  have r := (a.logical run).1.read
  rw [eq,(b.logical run).1.write] at r
  contradiction

structure Fixed (p : Posting v) (s : Source v n u) (cold : v.state 0 = Pair.initial B) : Prop where
  domain : ∀ i, (∃ e, Image p s i e) ↔
    active (_root_.W2.Stream.trace u.bytes cold p) i ∧ ¬ Inspects i
  range : ∀ e, (∃ i, Image p s i e) ↔ Marked s e
  exactPair : ∀ i e j f, Image p s i e → Image p s j f → (i = j ↔ e = f)

theorem fixed (p : Posting v) (cold : v.state 0 = Pair.initial B) (done : v.Finished n)
    (sep : Separates s) (readsUnique : ∀ a b : Port v n, a.read s = b.read s → a = b) :
    Fixed p s cold := by
  have run := (FieldOrder.canonical u cold p).1
  constructor
  · intro i
    constructor
    · rintro ⟨e,im⟩
      have hit := typed cold im
      refine ⟨fun off => hit.2 (hit.1.symm.trans off),?_⟩
      intro inspect0
      have info := inspections (n := n) cold p u i inspect0
      cases im with
      | rd a => exact info.2 a rfl
      | wr a =>
        have conflict := info.1.symm.trans (a.logical run).1.write
        contradiction
    rintro ⟨active0,none⟩
    cases e : (_root_.W2.Stream.trace u.bytes cold p).access i with
    | other => exact (active0 e).elim
    | write =>
      obtain ⟨a,rfl⟩ := (stores cold done p u i).mp e
      exact ⟨_,.wr a⟩
    | read =>
      obtain ⟨a,rfl⟩ := ((reads cold done p u i).mp e).resolve_right none
      exact ⟨_,.rd a⟩
  · intro e
    constructor
    · rintro ⟨i,m⟩
      cases m with
      | rd a => exact ⟨a,.inl rfl⟩
      | wr a => exact ⟨a,.inr rfl⟩
    rintro ⟨a,h|h⟩ <;> subst e
    · exact ⟨_,.rd a⟩
    · exact ⟨_,.wr a⟩
  intro i e j f x y
  cases x with
  | rd a =>
    cases y with
    | rd b =>
      rw [a.rd_iff b p]
      exact ⟨fun eq => congrArg (fun z => Port.read z s) eq,readsUnique a b⟩
    | wr b => exact iff_of_false (apart u cold p a b) (noMix s a b)
  | wr a =>
    cases y with
    | rd b => exact iff_of_false (apart u cold p b a).symm (noMix s b a).symm
    | wr b => exact sameStore cold p sep a b

theorem canonicalFixed (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (p : Posting v) :
    Fixed p (W2.Rise.model u fit h done).source h.cold :=
  fixed p h.cold done (canonicalSep u fit h done) (fun a b => (a.read_iff b u fit h done).mp)

#assert_proof_axioms canonicalCompare
#assert_proof_axioms sameStore
#assert_proof_axioms typed
#assert_proof_axioms noMix
#assert_proof_axioms apart
#assert_proof_axioms fixed
#assert_proof_axioms canonicalFixed
#print axioms canonicalFixed
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
