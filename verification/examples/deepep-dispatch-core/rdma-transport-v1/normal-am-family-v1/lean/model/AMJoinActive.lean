import AMJoinSource

/-! Active logical events, including every metadata inspection, have
exactly one representative on the augmented graph. No physical reader
is invented for an inspection in the supplied (left) summand. -/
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
    {F : Checks p → z.source.g.E} {i j : Event p}

abbrev Carrier (z : Supplied u fit h done) (p : Posting v) := z.source.g.E ⊕ Checks p

def Match (z : Supplied u fit h done) (p : Posting v) (i : Event p) (a : Carrier z p) :=
  maps (Channel.Image p z.source) Inspects i a

noncomputable def added (z : Supplied u fit h done) (p : Posting v) (R : Event p → Event p → Prop)
    (F : Checks p → z.source.g.E) :=
  program (ordered (EveningC.SerialCut.program (_root_.W2.Stream.trace u.bytes h.cold p)) R)
    z.source.g.p (Channel.Image p z.source) Inspects F

def combined (z : Supplied u fit h done) (p : Posting v) (X : Execution (Event p) Nat)
    (F : Checks p → z.source.g.E) :=
  execution X z.source.g.x (Channel.Image p z.source) Inspects F

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
variable {a b : Carrier z p}

theorem domain (fixed0 : OnGraph z) (i : Event p) :
    (∃ a, Match z p i a) ↔ active sch i := by
  have fx := fixed0.images p
  constructor
  · rintro ⟨e|x,hit⟩
    · exact ((fx.domain i).mp ⟨e,hit⟩).1
    change i = x.val at hit
    subst i
    intro off
    have con := (checkReads u h.cold x).symm.trans off
    contradiction
  intro active0
  by_cases test : Inspects i
  · exact ⟨.inr ⟨i,test⟩,rfl⟩
  obtain ⟨e,hit⟩ := (fx.domain i).mpr ⟨active0,test⟩
  exact ⟨.inl e,hit⟩

theorem identity (fixed0 : OnGraph z) (left : Match z p i a) (right : Match z p j b) :
    i = j ↔ a = b := by
  have fx := fixed0.images p
  cases a with
  | inl e =>
    cases b with
    | inl f => exact (fx.exactPair _ _ _ _ left right).trans ⟨congrArg Sum.inl,Sum.inl.inj⟩
    | inr y =>
      change j = y.val at right
      subst j
      exact ⟨fun eq => (((fx.domain i).mp ⟨e,left⟩).2 (eq.symm ▸ y.property)).elim,
        fun eq => by cases eq⟩
  | inr x =>
    change i = x.val at left
    subst i
    cases b with
    | inl f => exact ⟨fun eq => (((fx.domain j).mp ⟨f,right⟩).2 (eq ▸ x.property)).elim,
        fun eq => by cases eq⟩
    | inr y =>
      change j = y.val at right
      subst j
      exact ⟨fun eq => congrArg Sum.inr (Subtype.ext eq),
        fun eq => congrArg Subtype.val (Sum.inr.inj eq)⟩

theorem label (R : Event p → Event p → Prop) (F : Checks p → z.source.g.E)
    (hit : Match z p i a) : (sch).access i = (added z p R F).access a := by
  cases a with
  | inl e => exact (typed h.cold (i := i) (e := e) (s := z.source) hit).1
  | inr x =>
    change i = x.val at hit
    subst i
    exact checkReads u h.cold x

theorem reads (binds : Bound z p F) (run : Running z p R X)
    (hit : Match z p i a) (rd : (sch).access i = .read) :
    X.readValue i = (Z).readValue a ∧ Match z p (X.readsFrom i) ((Z).readsFrom a) := by
  cases a with
  | inl e => exact (run.observations _ _ hit).1 rd
  | inr x =>
    change i = x.val at hit
    subst i
    exact ⟨rfl,boundSource binds run x⟩

theorem writes (F : Checks p → z.source.g.E) (run : Running z p R X)
    (hit : Match z p i a) (wr : (sch).access i = .write) :
    ∃ e, a = .inl e ∧ Channel.Image p z.source i e ∧ (sch).value i = (added z p R F).writeValue a := by
  cases a with
  | inl e => exact ⟨e,rfl,hit,(run.observations _ _ hit).2 wr⟩
  | inr x =>
    change i = x.val at hit
    subst i
    have eq := (checkReads u h.cold x).symm.trans wr
    contradiction

#assert_proof_axioms domain
#assert_proof_axioms identity
#assert_proof_axioms label
#assert_proof_axioms reads
#assert_proof_axioms writes
#print axioms reads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
