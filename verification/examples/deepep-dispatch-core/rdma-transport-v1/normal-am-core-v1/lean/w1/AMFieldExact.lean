import AMFieldReach

/-! Cause forced by every consistent execution of a full program
or an independent prefix. The least run realizes all four exact tests
simultaneously. Extra causes of other runs are not excluded. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent Program)
open CommVerify.DeepEP.Normal (Use F XWord)
open EveningC.SerialCut (program)
open EveningC.Fields (operand needs)
open _root_.W2.Stream (Event Posting Ended Place pack pull take stage emit fetch byCut receiver)
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

variable {B : Launch} {v : Pair.Trace B}

def Forced (p : Posting v) (P : Program (Event p) Place Nat) (i j : Event p) :=
  ∀ Y, Consistent P Y → Y.cause i j

structure Signature (p : Posting v) (e : Ended v) (C : Event p → Event p → Prop) : Prop where
  pack : ∀ f g, C (_root_.W2.Stream.pack p e.issue g) (fetch p e f) ↔ needs f g
  pull : ∀ f g, C (_root_.W2.Stream.pull p e.issue g) (emit p e f) ↔ needs f g
  stage : ∀ f w, C (_root_.W2.Stream.stage p e w) (emit p e f) ↔ f = .x w
  take : ∀ f t, C (_root_.W2.Stream.take p e t) (emit p e f) ↔ operand f t

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) {i j : Event p} {k : Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "base" => ordered (program sch) (steps u cold p)

theorem allCause : Forced p base i j ↔ Chain (steps u cold p) i j :=
  ⟨fun all => all _ (canonical u cold p).1.valid,fun path _ ok => path.causal ok⟩

theorem sliceChain (path : Chain (steps u cold p) i j) (top : byCut sch k j) :
    byCut sch k i ∧ Chain (restricted (steps u cold p) (byCut sch k)) i j :=
  Deps.keepPath (T := steps u cold p) (R := steps u cold p) (live := byCut sch k)
    (fun a b h live => ⟨Deps.cutClosed u cold p k a b (inFlow u cold p a b h) live,h⟩)
    path top

theorem cutCause (top : byCut sch k j) :
    Forced p (maskP base (byCut sch k)) i j ↔ Chain (steps u cold p) i j := by
  constructor
  · intro all
    exact (all _ ((canonical u cold p).1.cuts k)).2.2
  intro path Y ok
  exact (sliceChain u cold p path top).2.causal
    (P := maskP (program sch) (byCut sch k)) ok

theorem actualCause (top : byCut sch k j) :
    (maskX (least sch (steps u cold p)) (byCut sch k)).cause i j ↔
      Chain (steps u cold p) i j :=
  ⟨fun h => h.2.2,fun h => ⟨(sliceChain u cold p h top).1,top,h⟩⟩

theorem describe (e : Ended v) {C : Event p → Event p → Prop}
    (output : ∀ i f, C i (emit p e f) ↔ Chain (steps u cold p) i (emit p e f))
    (snapshot : ∀ i f, C i (fetch p e f) ↔ Chain (steps u cold p) i (fetch p e f)) :
    Signature p e C :=
  ⟨fun f g => (snapshot _ f).trans (reachPack u cold p e f g),
    fun f g => (output _ f).trans (reachPull u cold p e f g),
    fun f w => (output _ f).trans (reachStage u cold p e f w),
    fun f t => (output _ f).trans (reachTake u cold p e f t)⟩

theorem exactFull (e : Ended v) : Signature p e (Forced p base) :=
  describe u cold p e (fun _ _ => allCause u cold p) (fun _ _ => allCause u cold p)

theorem exactLeast (e : Ended v) : Signature p e (least sch (steps u cold p)).cause :=
  describe u cold p e (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem outputLive (e : Ended v) (done : e.last < k) (f : F) :
    byCut sch k (emit p e f) ∧ byCut sch k (fetch p e f) := by
  have hit := (receiver (n := k) u.bytes cold p e (.x 0) 0 f).2.2.2
  exact ⟨(_root_.W2.Mask.wr.mp (hit.1.mpr done)).1,
    (_root_.W2.Mask.rd.mp (hit.2.mpr done)).1⟩

theorem exactCut (e : Ended v) (done : e.last < k) :
    Signature p e (Forced p (maskP base (byCut sch k))) :=
  describe u cold p e
    (fun _ f => cutCause u cold p (outputLive u cold p e done f).1)
    (fun _ f => cutCause u cold p (outputLive u cold p e done f).2)

theorem exactActual (e : Ended v) (done : e.last < k) :
    Signature p e (maskX (least sch (steps u cold p)) (byCut sch k)).cause :=
  describe u cold p e
    (fun _ f => actualCause u cold p (outputLive u cold p e done f).1)
    (fun _ f => actualCause u cold p (outputLive u cold p e done f).2)

#assert_proof_axioms allCause
#assert_proof_axioms sliceChain
#assert_proof_axioms cutCause
#assert_proof_axioms actualCause
#assert_proof_axioms describe
#assert_proof_axioms exactFull
#assert_proof_axioms exactLeast
#assert_proof_axioms outputLive
#assert_proof_axioms exactCut
#assert_proof_axioms exactActual
#print axioms exactCut
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
