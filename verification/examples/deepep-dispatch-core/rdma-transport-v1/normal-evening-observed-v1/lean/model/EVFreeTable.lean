import EVFreeQuery

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F)
open SourceOrder SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 920000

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

def QueueOrder (p : Posting v) (k : Nat) (T : Execution (Carrier model0 p ⊕ Node) Nat) :=
  n ≤ k → ∀ d, ∀ x : Visit v d n, ∀ f,
    T.cause (.inl (emitter model0 p x f)) (.inl (.inl (queueRead model0 x.row f)))

theorem forThisKey {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat} (g : Resolved model0 p H Y) (ok : Consistent (joinedP H k) T)
    (d : D) (r : R) (s : S) (t j : Nat) :
    Reports u fit h done p H Y k T d r s t j ↔
    n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ∧
    ∀ x : Visit v d n, x.row.r = r → originKey x = (s,t) → ∀ f,
      T.cause (.inl (emitter model0 p x f)) (.inl (.inl (queueRead model0 x.row f))) := by
  have host := hostQuery u fit h done g ok d r s t j
  constructor
  · rintro ⟨x,rank,key,num,inspect0,one,all⟩
    obtain ⟨le,entry⟩ := host.mpr
      ⟨x,rank,key,num,inspect0,one,fun f => ⟨(all f).1,(all f).2.1⟩⟩
    refine ⟨le,entry,?_⟩
    intro y yr yk f
    rw [one y yr (.inl yk)]
    exact (all f).2.2.earlier
  rintro ⟨le,entry,edges⟩
  obtain ⟨x,rank,key,num,inspect0,one,all⟩ := host.mp ⟨le,entry⟩
  refine ⟨x,rank,key,num,inspect0,one,?_⟩
  intro f P src a
  have facts := (hostOnly u fit h done g.strength.fixed g.recorded ok x f src a).mp (all f).2
  exact ⟨(all f).1,(all f).2,
    ((fetchOnly u fit h done g.strength.fixed g.recorded ok x f).mpr
      (fun _ => edges x rank key f) src a).mpr facts⟩

theorem allQueries {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat} (g : Resolved model0 p H Y) (ok : Consistent (joinedP H k) T) :
    (∀ d r s t j, n ≤ k ∧ (Output.keys B d r)[j]? = some (s,t) ↔
      Reports u fit h done p H Y k T d r s t j) ↔ QueueOrder u fit h done p k T := by
  constructor
  · intro all le d x f
    have key : (Output.keys B d x.row.r)[number x]? = some ((originKey x).1,(originKey x).2) :=
      x.row.actual.source
    have hit := (all _ _ _ _ _).mp ⟨le,key⟩
    exact ((forThisKey u fit h done g ok _ _ _ _ _).mp hit).2.2 x rfl rfl f
  intro edges d r s t j
  rw [forThisKey u fit h done g ok d r s t j]
  exact ⟨fun yes => ⟨yes.1,yes.2,fun x _ _ => edges yes.1 _ x⟩,
    fun yes => ⟨yes.1,yes.2.1⟩⟩

theorem queueOfEdges {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat} {T : Execution (Carrier model0 p ⊕ Node) Nat} (g : Resolved model0 p H Y) (ok : Consistent (joinedP H k) T) (edges : Enforces u fit h done p H k (Fuse.dataPart T)) :
    QueueOrder u fit h done p k T :=
  (allQueries u fit h done g ok).mp (mixedQuery u fit h done g ok edges)

#assert_proof_axioms forThisKey
#assert_proof_axioms allQueries
#assert_proof_axioms queueOfEdges
#print axioms queueOfEdges
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
