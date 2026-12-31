import AMFieldIndependent

/-! The four tests for forced cause also hold on every independent
ByRead cut of the same original steps program, including a tied read
and deposit. No assumption about choosing one global extension is used. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting Issue Ended byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (tick : Issue v → Nat)
    {i j : Event p} {k : Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => raw u.bytes cold p tick
local notation "window0" => byCut alt k
local notation "base" => ordered (program sch) (steps u cold p)

theorem rawCause (h : ByRead p tick) (top : window0 j) :
    Forced p (maskP base window0) i j ↔ Chain (steps u cold p) i j := by
  constructor
  · intro all
    exact (all _ (((least_iff u cold p tick).mpr h).1 k).valid).2.2
  intro path X ok
  have g := directBuilds u cold p tick (R := steps u cold p) h (fun _ _ e => e) k
  exact cutCarry u cold p tick h g ok path top

theorem rawActualCause (h : ByRead p tick) (top : window0 j) :
    (maskX (least sch (steps u cold p)) window0).cause i j ↔ Chain (steps u cold p) i j :=
  ⟨fun e => e.2.2,fun path => (rawCause u cold p tick h top).mpr path _
    (((least_iff u cold p tick).mpr h).1 k).valid⟩

theorem exactRawCut (h : ByRead p tick) (e : Ended v) (done : e.last < k) :
    Signature p e (Forced p (maskP base window0)) :=
  describe u cold p e
    (fun a f => rawCause u cold p tick (i := a) (j := _root_.W2.Stream.emit p e f)
      (k := k) h (outputLive u cold p e done f).1)
    (fun a f => rawCause u cold p tick (i := a) (j := _root_.W2.Stream.fetch p e f)
      (k := k) h (outputLive u cold p e done f).2)

theorem exactRawActual (h : ByRead p tick) (e : Ended v) (done : e.last < k) :
    Signature p e (maskX (least sch (steps u cold p)) window0).cause :=
  describe u cold p e
    (fun a f => rawActualCause u cold p tick (i := a) (j := _root_.W2.Stream.emit p e f)
      (k := k) h (outputLive u cold p e done f).1)
    (fun a f => rawActualCause u cold p tick (i := a) (j := _root_.W2.Stream.fetch p e f)
      (k := k) h (outputLive u cold p e done f).2)

theorem rawMinimal {R : Event p → Event p → Prop} (h : ByRead p tick)
    (sub : ∀ a b, R a b → flow u cold p a b) (n : Nat) :
    (∀ Y, Consistent (maskP (ordered (program sch) R) (byCut alt n)) Y →
      Consistent (maskP base (byCut alt n)) Y) ↔
    ∀ a b, steps u cold p a b → byCut alt n b → R a b := by
  constructor
  · intro all a b edge top
    have past := rawClosed u cold p tick h n
    have ok := all _ (Deps.closedLeast u cold p sub past)
    have left := past a b (inFlow u cold p a b edge) top
    have forced := ok.programOrderCausal (a := a) (b := b) ⟨left,top,edge⟩
    exact Deps.essential_direct u cold p (required u cold p edge) R sub forced.2.2
  intro keep Y ok
  exact weaken (P := maskP (ordered (program sch) R) (byCut alt n))
    (R := restricted (steps u cold p) (byCut alt n))
    (fun a b edge => ⟨edge.1,edge.2.1,keep a b edge.2.2 edge.2.1⟩) ok

#assert_proof_axioms rawCause
#assert_proof_axioms rawActualCause
#assert_proof_axioms exactRawCut
#assert_proof_axioms exactRawActual
#assert_proof_axioms rawMinimal
#print axioms exactRawCut
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
