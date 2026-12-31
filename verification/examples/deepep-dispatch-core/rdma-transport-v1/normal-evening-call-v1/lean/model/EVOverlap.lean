import EVTransfer

/-! Shared observations for independently supplied source executions,
including different prefixes and different traces. Equality of writer
*labels* follows even for equal-valued messages. Additional unconstrained
cause edges between nonconflicting events need not be preserved. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q a : Posting w}
    {H : Checks a → z.source.g.E} {Y : Execution (Carrier z a) Nat}
    {X : Execution (Event p) Nat} {T : Execution (Event q) Nat}
    {i j : Event p} {e f : Carrier z a}

local notation "src0" => _root_.W2.Stream.trace u.bytes cold p
local notation "dst0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "graph0" => added z a (Join.guarded u h.cold a m) H
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {v' : Pair.Trace B} {init : v'.state 0 = Pair.initial B}
    {p' : Posting v'} {X' : Execution (Event p') Nat} {i' j' : Event p'}
local notation "tag0" => _root_.W2.Stream.label
local notation "alt0" => _root_.W2.Stream.trace u.bytes init p'

theorem carrierOf (obs : Observes z a H Y cold n X) (fixed0 : OnGraph z)
    (present : byCut src0 n i) :
    ∃ e, Touch z a cold n i e ∧ ∀ f, Touch z a cold n i f → f = e := by
  obtain ⟨e,hit⟩ := (obs.domain i).mpr present
  exact ⟨e,hit,fun _ second => (Touch.same second hit fixed0).mp rfl⟩

theorem agreeRead (fixed0 : OnGraph z)
    (left : Observes z a H Y cold n X) (right : Observes z a H Y init k X')
    (key : tag0 p i = tag0 p' i')
    (lft : (prefixAt u.bytes cold p n).access i = .read)
    (rgt : (prefixAt u.bytes init p' k).access i' = .read) :
    tag0 p (X.readsFrom i) = tag0 p' (X'.readsFrom i') ∧
    X.readValue i = X'.readValue i' ∧
    ∃ e, Touch z a cold n i e ∧ Touch z a init k i' e ∧
      Touch z a cold n (X.readsFrom i) (Y.readsFrom e) ∧
      Touch z a init k (X'.readsFrom i') (Y.readsFrom e) ∧
      ∀ t r word,
        EveningC.Read (maskP graph0 (Live z a t)) (maskX Y (Live z a t)) e r word ↔
          Live z a t e ∧ r = Y.readsFrom e ∧ word = X.readValue i := by
  obtain ⟨e,le⟩ := (left.domain i).mpr (_root_.W2.Mask.rd.mp lft).1
  obtain ⟨f,ri⟩ := (right.domain i').mpr (_root_.W2.Mask.rd.mp rgt).1
  have eq := (Touch.same le ri fixed0).mp key
  subst f
  obtain ⟨r,read0,gate0⟩ := left.reads i e le lft
  obtain ⟨s,read1,_⟩ := right.reads i' e ri rgt
  refine ⟨(Touch.same r s fixed0).mpr rfl,read0.loaded.symm.trans read1.loaded,
    e,le,ri,r,s,?_⟩
  intro t src word
  constructor
  · intro access0
    exact ⟨(_root_.W2.Mask.rd.mp access0.read).1,access0.source.symm,
      access0.loaded.symm.trans read0.loaded⟩
  rintro ⟨live,rfl,rfl⟩
  exact (gate0 t).mpr live

theorem agreePair (fixed0 : OnGraph z)
    (left : Observes z a H Y cold n X) (right : Observes z a H Y init k X')
    (key : tag0 p i = tag0 p' i') (other : tag0 p j = tag0 p' j')
    (li : byCut src0 n i) (lj : byCut src0 n j)
    (ri : byCut alt0 k i') (rj : byCut alt0 k j') :
    (i = j ↔ i' = j') ∧
    (conflict (program src0) i j ↔ conflict (program alt0) i' j') ∧
    (X.coherence i j ↔ X'.coherence i' j') ∧
    (conflict (program src0) i j → (X.cause i j ↔ X'.cause i' j')) := by
  obtain ⟨e,le⟩ := (left.domain i).mpr li
  obtain ⟨f,lf⟩ := (left.domain j).mpr lj
  obtain ⟨r,rr⟩ := (right.domain i').mpr ri
  obtain ⟨s,rs⟩ := (right.domain j').mpr rj
  have same1 := (Touch.same le rr fixed0).mp key
  have same2 := (Touch.same lf rs fixed0).mp other
  subst r
  subst s
  obtain ⟨id1,a1,o1,c1,_⟩ := left.pairs i j e f le lf
  obtain ⟨id2,a2,o2,c2,_⟩ := right.pairs i' j' e f rr rs
  have conflict0 : conflict (program src0) i j ↔ conflict (program alt0) i' j' := by
    simp only [conflict,EveningC.SerialCut.program,a1,a2,(left.labels _ _ le).1,(left.labels _ _ lf).1,
      (right.labels _ _ rr).1,(right.labels _ _ rs).1]
  exact ⟨id1.trans id2.symm,conflict0,o1.trans o2.symm,
    fun c => (c1 c).trans (c2 (conflict0.mp c)).symm⟩

/-- Different read sources cannot be hidden behind independent choices
of a least joined witness. These X do not have to coincide. -/
theorem noFork {J : Checks a → z.source.g.E} {Z : Execution (Carrier z a) Nat}
    (fixed0 : OnGraph z)
    (one : Join.Recorded z a H Y) (two : BasisGraph z a J Z)
    (left : Observes z a H Y cold n X) (right : Observes z a J Z init k X')
    (key : tag0 p i = tag0 p' i')
    (lft : (prefixAt u.bytes cold p n).access i = .read)
    (rgt : (prefixAt u.bytes init p' k).access i' = .read)
    (different : tag0 p (X.readsFrom i) ≠ tag0 p' (X'.readsFrom i') ∨
      X.readValue i ≠ X'.readValue i') : False := by
  have moved := attach one two (fun J Z => Observes z a J Z init k X') right
  obtain ⟨rf,value,_⟩ := agreeRead fixed0 left moved key lft rgt
  exact different.elim (fun bad => bad rf) (fun bad => bad value)

#assert_proof_axioms carrierOf
#assert_proof_axioms agreeRead
#assert_proof_axioms agreePair
#assert_proof_axioms noFork
#print axioms noFork
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
