import AMJoinActive

/-! Pairwise address aliasing and coherence are compared on the
actual union, including inspections, not only on the port image. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F

theorem addressRep (binds : Bound z p F) (run : Running z p R X) (hit : Match z p i a) :
    ∃ w e, Channel.Image p z.source w e ∧ (orig).address w = (orig).address i ∧
      z.source.g.p.address e = (G).address a := by
  cases a with
  | inl e => exact ⟨i,e,hit,rfl,rfl⟩
  | inr x =>
    change i = x.val at hit
    subst i
    exact ⟨_,_,boundSource binds run x,run.exactRun.full.valid.rfSameAddress (checkReads u h.cold x),rfl⟩

theorem sameAddress (binds : Bound z p F) (run : Running z p R X)
    (left : Match z p i a) (right : Match z p j b) :
    (orig).address i = (orig).address j ↔ (G).address a = (G).address b := by
  obtain ⟨l,e,x,pl,ql⟩ := addressRep binds run left
  obtain ⟨r,f,y,pr,qr⟩ := addressRep binds run right
  rw [← pl,← pr,← ql,← qr]
  exact (run.conflicts l r e f x y).1

theorem sameCo (F : Checks p → z.source.g.E) (run : Running z p R X)
    (left : Match z p i a) (right : Match z p j b) :
    X.coherence i j ↔ (combined z p X F).coherence a b := by
  constructor
  · intro co
    obtain ⟨wi,wj,_⟩ := run.exactRun.full.valid.coherenceTyped co
    obtain ⟨e,rfl,m,_⟩ := writes F run left wi
    obtain ⟨f,rfl,n0,_⟩ := writes F run right wj
    exact (run.conflicts _ _ _ _ m n0).2.1.mp co
  intro co
  cases a <;> cases b
  · exact (run.conflicts _ _ _ _ left right).2.1.mpr co
  all_goals cases co

theorem sameCause (fixed0 : OnGraph z) (F : Checks p → z.source.g.E)
    (run : Running z p R X) (exact0 : Realizes z p z.source.g.x.cause X)
    (left : Match z p i a) (right : Match z p j b) :
    X.cause i j ↔ (combined z p X F).cause a b :=
  (logical (N := Inspects) (R := Channel.Image p z.source) (Y := z.source.g.x)
    run.exactRun.full.valid ⟨exact0,fun _ _ _ _ x y =>
      (fixed0.images p).exactPair _ _ _ _ x y⟩ left right).symm

theorem together (fixed0 : OnGraph z) (binds : Bound z p F)
    (run : Running z p R X) (exact0 : Realizes z p z.source.g.x.cause X) :
    Consistent G Z :=
  joined run.exactRun.full.valid z.source.g.ok (sourceJoin fixed0 binds run exact0)

#assert_proof_axioms addressRep
#assert_proof_axioms sameAddress
#assert_proof_axioms sameCo
#assert_proof_axioms sameCause
#assert_proof_axioms together
#print axioms together
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
