import EVMixedReads

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 690000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
open Pulse (Node)
open WireBridge (Observed slice)
open EveningC (Read)
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution
local notation "msk" => Live model0 p
local notation "joinedP" f:arg l:arg => _root_.W2.Mask.program (WireBridge.code model0 p f)
    (WireBridge.slice model0 p l)
local notation "joinedY" f:arg x:arg l:arg => _root_.W2.Mask.execution (WireBridge.run model0 p f x)
    (WireBridge.slice model0 p l)

local notation "dataP" f:arg l:arg => cutP (WireBridge.base model0 p f) (Live model0 p l)
local notation "visible0" => Joined model0 p (Exposed u fit h done)

/-- Even freezing all controls, co, cause and other reads does not
impose the reference RF for raw ingress. Both executions satisfy
the same data residual edge contract. -/
def RawDifference (a : Posting v) (f : Checks a → (model0).source.g.E)
    (X : Execution (Carrier model0 a) Nat) :=
  let P := cutP (WireBridge.code model0 a f) (WireBridge.slice model0 a n)
  let R0 := cutY (WireBridge.run model0 a f X) (WireBridge.slice model0 a n)
  ∃ r w : Carrier model0 a, ¬ Named u fit h done a (.inl r) ∧
    P.access (.inl r) = .read ∧ P.initializes (.inl w) ∧
    R0.coherence (.inl w) (R0.readsFrom (.inl r)) ∧
    ∃ T, Consistent P T ∧ Observed v n n T ∧
      Enforces u fit h done a f n (Fuse.dataPart T) ∧
      T.cause = R0.cause ∧ T.coherence = R0.coherence ∧
      T.readsFrom (.inl r) = .inl w ∧ T.readsFrom (.inl r) ≠ R0.readsFrom (.inl r) ∧
      T.readValue (.inl r) = P.writeValue (.inl w) ∧
      ∀ j, j ≠ .inl r → T.readsFrom j = R0.readsFrom j ∧ T.readValue j = R0.readValue j

theorem mixedFailure {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y) {d : D}
    (x : Visit v d n) : RawDifference u fit h done p H Y := by
  obtain ⟨r,w,out,rd,init,co,_⟩ := byteException u fit h done g x
  obtain ⟨ok,obs,edges,_⟩ := ownMixed u fit h done fixed0 g n
  let P := joinedP H n
  let X := joinedY H Y n
  have mixedCo : X.coherence (.inl w) (X.readsFrom (.inl r)) := co
  have read : P.access (.inl r) = .read := rd
  have quiet := mixedInert u fit h done fixed0 g n (.inl r) read out
  have typed := ok.coherenceTyped mixedCo
  obtain ⟨T,good,same,order,rf,val,others⟩ := changeRead ok read typed.1
    (typed.2.2.trans (ok.rfSameAddress read)) quiet.1 quiet.2
  refine ⟨r,w,out,rd,init,mixedCo,T,good,?_,?_,same,order,rf,?_,val,others⟩
  · intro j hit live
    exact (others (.inr j) (by intro e; cases e)).2.trans (obs j hit live)
  · intro i j hit
    change T.cause (.inl (.inl i)) (.inl (.inl j))
    rw [same]
    exact edges i j hit
  intro equality
  have loop : X.coherence (.inl w) (.inl w) := by
    have hw : X.readsFrom (.inl r) = .inl w := equality.symm.trans rf
    rw [← hw]
    exact (congrArg (fun b => X.coherence b (X.readsFrom (.inl r))) hw).mpr mixedCo
  exact ok.coherenceIrrefl _ loop

#assert_proof_axioms mixedFailure
#print axioms mixedFailure
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
