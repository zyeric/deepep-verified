import EVQueryAt

/-! Only one noninitial store exists at a delivered output address.
The host and the separate queue fetch therefore reduce to a single
edge each. Only the former is in the logical image. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open EveningC (Read readOf)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v} {d : D}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {H : Checks p → z.source.g.E} {Y Z : Execution (Carrier z p) Nat}
local notation "cutP" => _root_.W2.Mask.program
local notation "code0" => added z p (Join.guarded u h.cold p n) H
local notation "P0" => cutP (code0) (Live z p k)

/-- This applies to both output readers, including at inactive cuts.
No writer order is postulated for the candidate execution. -/
theorem soleOutput (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent (P0) Z) (x : Visit v d n) (f : F) (r : z.source.g.E)
    (orig : Read z.source.g.p z.source.g.x r ((z.source.m d).writer x.row (.output f))
      ((u.bytes d).value x.row f))
    (gate : (P0).access (.inl r) = .read → n ≤ k) :
    (∀ w a, Read (P0) Z (.inl r) w a ↔
      n ≤ k ∧ w = emitter z p x f ∧ a = resultWord u x f) ↔
    (n ≤ k → Z.cause (emitter z p x f) (.inl r)) := by
  constructor
  · exact fun all le => ((all (emitter z p x f) (resultWord u x f)).mpr ⟨le,rfl,rfl⟩).earlier
  intro edge
  have field := fieldAt fixed0 g x f
  have canonical (le : n ≤ k) :
      Read (P0) Z (.inl r) (emitter z p x f) (resultWord u x f) := by
    have rd : (P0).access (.inl r) = .read :=
      _root_.W2.Mask.rd.mpr ⟨(Join.full_iff fixed0 p k).mpr le _,orig.read⟩
    have active := (field.physical k (emitter z p x f)).mpr
      ⟨Nat.lt_of_lt_of_le x.line.ended le,rfl⟩
    have source : Z.readsFrom (.inl r) = emitter z p x f := by
      apply ok.readsFromUnique rd (edge le)
      intro i wr same
      have loc : (P0).address i = (P0).address (emitter z p x f) :=
        same.trans orig.same.symm
      by_cases init : (P0).initializes i
      · exact .inr (.inl (ok.initializationCoherent wr active.1 loc init active.2.1))
      exact .inl ((field.physical k i).mp ⟨wr,init,loc.trans active.2.2⟩).2
    exact readOf ok rd (edge le) source ((ok.valueAgreement rd).trans
      ((congrArg (P0).writeValue source).trans field.value))
  intro w a
  constructor
  · intro hit
    have le := gate hit.read
    have force := canonical le
    exact ⟨le,hit.source.symm.trans force.source,hit.loaded.symm.trans force.loaded⟩
  rintro ⟨le,rfl,rfl⟩
  exact canonical le

theorem freeQueue (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent (P0) Z) (x : Visit v d n) (f : F) :
    (∀ w a, Read (P0) Z (.inl (queueRead z x.row f)) w a ↔
      n ≤ k ∧ w = emitter z p x f ∧ a = resultWord u x f) ↔
    (n ≤ k → Z.cause (emitter z p x f) (.inl (queueRead z x.row f))) := by
  have orig := (queueNames z x.row f).2.1
  apply soleOutput fixed0 g ok x f _ orig
  intro rd
  exact ((((g.visits d x).outputs f).2 k).2).mp
    ((Join.atDevice g.actual orig k).mpr (_root_.W2.Mask.rd.mp rd).1)

#assert_proof_axioms soleOutput
#assert_proof_axioms freeQueue
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
