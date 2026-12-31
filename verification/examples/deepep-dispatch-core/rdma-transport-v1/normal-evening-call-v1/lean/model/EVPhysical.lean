import EVSnapshot

/-! Reverse queries for an arbitrary transferred source execution.
Recover a single row and its event evidence for every field. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000
open CommVerify.DeepEP.Normal (F)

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

def LiveRow (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat)
    (cold : v.state 0 = Pair.initial B) (k : Nat)
    {p : Posting v} (X : Execution (Event p) Nat) {d : D} (x : Visit w d m) :=
  RowAt z a H Y x ∧ x.clock.finish < k ∧
  ∀ f, ∃ i, Retrieved z a H Y cold k X i x f

theorem liveRow_iff (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T)
    (le : k ≤ n) {d : D} (x : Visit w d m) :
    LiveRow z a H Y cold k X x ↔ x.clock.finish < k :=
  ⟨fun hit => hit.2.1,fun early => ⟨rowAt s0.strength.fixed s0.recorded x,early,
    fun f => (fetch_iff s0 lift le x f).mp early⟩⟩

theorem invertWrite (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T)
    (le : k ≤ n) (d : D) (r : R) (b : Nat) (f : F) (e : Carrier z a) :
    Written z a H k d r b f e ↔ ∃ x : Visit w d m,
      x.row.r = r ∧ number x = b ∧ e = emitter z a x f ∧ LiveRow z a H Y cold k X x := by
  rw [written_iff s0.strength.fixed]
  apply exists_congr
  intro x
  rw [liveRow_iff s0 lift le x]
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

theorem invertCell (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T)
    (le : k ≤ n) (d : D) (r : R) (s : S) (t b : Nat) (f : F) (word : Nat) :
    Night.Cell X k d r s t b f word ↔ ∃ x : Visit w d m,
      x.row.r = r ∧ originKey x = (s,t) ∧ number x = b ∧ word = resultWord u x f ∧
      LiveRow z a H Y cold k X x := by
  rw [recoveredCell s0 lift le]
  constructor
  · rintro ⟨key,e,write,value⟩
    obtain ⟨x,rank,pos,eq,row⟩ := (invertWrite s0 lift le _ _ _ _ _).mp write
    subst e
    have index := row.1.index
    rw [rank,pos] at index
    exact ⟨x,rank,Option.some.inj (index.symm.trans key),pos,
      value.symm.trans (row.1.fields f).value,row⟩
  rintro ⟨x,rank,key,pos,value,row⟩
  have index := row.1.index
  rw [rank,pos,key] at index
  exact ⟨index,emitter z a x f,(invertWrite s0 lift le _ _ _ _ _).mpr
    ⟨x,rank,pos,rfl,row⟩,(row.1.fields f).value.trans value.symm⟩

/-- The source cut and the target writes have the same cells, with
one visit for all duplicates of a key or destination row. -/
structure Physical (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat)
    (cold : v.state 0 = Pair.initial B) (k : Nat)
    {p : Posting v} (X : Execution (Event p) Nat) : Prop where
  events : Observes z a H Y cold k X
  writes : ∀ d r b f e,
    Written z a H k d r b f e ↔ ∃ x : Visit w d m,
      x.row.r = r ∧ number x = b ∧ e = emitter z a x f ∧ LiveRow z a H Y cold k X x
  cells : ∀ d r s t b f word,
    Night.Cell X k d r s t b f word ↔ ∃ x : Visit w d m,
      x.row.r = r ∧ originKey x = (s,t) ∧ number x = b ∧ word = resultWord u x f ∧
      LiveRow z a H Y cold k X x
  gate : ∀ d, ∀ x : Visit w d m, LiveRow z a H Y cold k X x ↔ x.clock.finish < k

theorem physical (s0 : Shared z a H Y) (lift : Linked z a H Y n cold X T)
    (le : k ≤ n) : Physical z a H Y cold k X :=
  ⟨(lift.prefixViews k le).2,invertWrite s0 lift le,invertCell s0 lift le,
    fun _ x => liveRow_iff s0 lift le x⟩

#assert_proof_axioms liveRow_iff
#assert_proof_axioms invertWrite
#assert_proof_axioms invertCell
#assert_proof_axioms physical
#print axioms physical
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
