import EVNativeSerial

/-! Ticket numbers for the ingress plane of the native reference graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteIndex

open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (Q)
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open CommVerify.DeepEP.Normal.Chain.Channel (Mem)
open Q1.Progress.Evening (Provider)
open Entrance
open Reference (Parts Component)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option synthInstance.maxSize 4096

structure LocalIndex {E A : Type} (P : Program E A Nat) (X : Execution E Nat) where
  number : E → Nat
  writes : ∀ i j, P.access i = .write → P.access j = .write → P.address i = P.address j →
    (X.coherence i j ↔ number i < number j)
  fromWrite : ∀ i, number (X.readsFrom i) = number i

section Memory
variable {a : CommVerify.DeepEP.Normal.Chain.Channel} {s : D}

/-- Unlike Mem.number, this names the ticket also at each take. -/
def memTicket : a.Mem s → Nat
  | .old _ => 0
  | .put i _ => i.val + 1
  | .take _ _ i _ => i.val + 1

theorem onWriter {x : a.Mem s} (w : Mem.kind x = .write) :
    memTicket x = Mem.number x := by
  cases x with
  | old => rfl
  | put => rfl
  | take r data i b => exact False.elim (Mem.nw r data i b w)

def memoryIndex (ch : D) (bytes : Nat → ByteIx → Nat) (init : Nat → Nat) :
    LocalIndex (Mem.prog (a := a) (s := s) ch bytes init) (Mem.ex ch bytes init) := by
  refine ⟨memTicket, ?_, ?_⟩
  · intro i j wi wj addr
    change Mem.kind i = .write at wi
    change Mem.kind j = .write at wj
    change Mem.address ch i = Mem.address ch j at addr
    change (Mem.kind i = .write ∧ Mem.kind j = .write ∧ Mem.address ch i = Mem.address ch j ∧
      Mem.number i < Mem.number j) ↔ memTicket i < memTicket j
    rw [onWriter wi, onWriter wj]
    exact ⟨fun e => e.2.2.2, fun e => ⟨wi,wj,addr,e⟩⟩
  · intro i
    cases i <;> rfl

def generatedIndex (h : a.Valid) (c : D) (p : a.Packing) (t : a.Clock)
    (ready : ∀ r, t.Timed c r) (later : Output.Evening.Model.Later t) (prior : D → Nat → Nat)
    (init : Reader → Q.Cell → Nat) (s : D) :
    let j := Output.Evening.Model.joint h c p t ready later prior init
    LocalIndex (j.flow.graph s).p (j.flow.graph s).x :=
  memoryIndex c (p.value s) (prior s)

def repackIndex {h : a.Valid} {c : D} {p q : a.Packing} (eq : p = q)
    (j : a.Joint h c p) (s : D) (idx : LocalIndex (j.flow.graph s).p (j.flow.graph s).x) :
    let k := Original.changePack eq j
    LocalIndex (k.flow.graph s).p (k.flow.graph s).x := by
  cases eq
  exact idx

def repackEvent {h : a.Valid} {c : D} {p q : a.Packing} (eq : p = q)
    (j : a.Joint h c p) (s : D) (x : j.flow.E s) :
    (Original.changePack eq j).flow.E s := by
  cases eq
  exact x

theorem repackNumber {h : a.Valid} {c : D} {p q : a.Packing} (eq : p = q)
    (j : a.Joint h c p) (s : D) (idx : LocalIndex (j.flow.graph s).p (j.flow.graph s).x)
    (x : j.flow.E s) :
    (repackIndex eq j s idx).number (repackEvent eq j s x) = idx.number x := by
  cases eq
  rfl
end Memory

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "raw0" => W2PO.Sparse.raw parts0

private noncomputable def originalIndex (d c s : D) :
    let j := ((Entrance.run b0) d).run c
    LocalIndex (j.flow.graph s).p (j.flow.graph s).x :=
  generatedIndex ((b0 d).plan.valid c) c ((b0 d).plan.packed c) ((b0 d).clock c)
    ((b0 d).timed c) ((b0 d).later c) (fun _ _ => 0) (fun _ _ => 0) s

noncomputable def ingressIndex (d c s : D) :
    let p := Parts.family parts0 (.ingress d c s)
    LocalIndex p.p p.x :=
  repackIndex (Original.packing b0 d c) (((Entrance.run b0) d).run c) s (originalIndex u fit h done d c s)

private noncomputable def rawNumber : (raw0).E → Nat
  | ⟨.ingress d c s,x⟩ => (ingressIndex u fit h done d c s).number x
  | ⟨.queue _ _ _,_⟩ => 0

private def keepNumber {E : Type} (f : E → Nat) : DHost.Append.Node E → Nat
  | .keep a => f a
  | _ => 0

noncomputable def nativeNumber : (model0).source.g.E → Nat
  | ⟨false,a⟩ => keepNumber (keepNumber (rawNumber u fit h done)) a
  | ⟨true,_⟩ => 0

def embed (d c s : D) (x : (Parts.family parts0 (.ingress d c s)).E) : (model0).source.g.E :=
  SourceNative.putBack u fit h done ⟨.ingress d c s,x⟩

theorem numberAt (d c s : D) (x : (Parts.family parts0 (.ingress d c s)).E) :
    nativeNumber u fit h done (embed u fit h done d c s x) =
      (ingressIndex u fit h done d c s).number x := rfl

/-- The explicit transport of an original Mem constructor into the
    normalized ingress component. -/
noncomputable def memEvent (d c s : D) (x : ((Consumer.plan b0 d).chan c).Mem s) :
    (Parts.family parts0 (.ingress d c s)).E :=
  repackEvent (Original.packing b0 d c) (((Entrance.run b0) d).run c) s x

theorem atIngress (d c s : D) (x : ((Consumer.plan b0 d).chan c).Mem s) :
    nativeNumber u fit h done (embed u fit h done d c s (memEvent u fit h done d c s x)) =
      memTicket x :=
  repackNumber (Original.packing b0 d c) (((Entrance.run b0) d).run c) s
    (originalIndex u fit h done d c s) x

theorem atIngressOld (d c s : D) (addr : Nat) :
    nativeNumber u fit h done (embed u fit h done d c s (memEvent u fit h done d c s (.old addr))) = 0 :=
  atIngress u fit h done d c s (.old addr)

theorem atIngressPut (d c s : D) (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) :
    nativeNumber u fit h done (embed u fit h done d c s (memEvent u fit h done d c s (.put i b))) = i.val + 1 :=
  atIngress u fit h done d c s (.put i b)

theorem atIngressTake (d c s : D) (r : Reader) (data : Bool)
    (i : ((Consumer.plan b0 d).chan c).T s) (b : ByteIx) :
    nativeNumber u fit h done (embed u fit h done d c s (memEvent u fit h done d c s (.take r data i b))) = i.val + 1 :=
  atIngress u fit h done d c s (.take r data i b)

theorem ingressReadsFrom (d c s : D) (x : (Parts.family parts0 (.ingress d c s)).E) :
    (model0).source.g.x.readsFrom (embed u fit h done d c s x) =
      embed u fit h done d c s ((Parts.family parts0 (.ingress d c s)).x.readsFrom x) := rfl

theorem ingressCo (d c s : D) (x y : (Parts.family parts0 (.ingress d c s)).E) :
    (model0).source.g.x.coherence (embed u fit h done d c s x) (embed u fit h done d c s y) ↔
      (Parts.family parts0 (.ingress d c s)).x.coherence x y := by
  have outer :
      (model0).source.g.x.coherence (embed u fit h done d c s x) (embed u fit h done d c s y) ↔
        (raw0).x.coherence ⟨.ingress d c s,x⟩ ⟨.ingress d c s,y⟩ :=
    Union.same (Collate.pair shell0 (cells0).g)
      (rel := fun tag => (Collate.pair shell0 (cells0).g tag).x.coherence) (i := false)
      (x := .keep (.keep ⟨.ingress d c s,x⟩)) (y := .keep (.keep ⟨.ingress d c s,y⟩))
  exact outer.trans (Union.same (Parts.family parts0) (i := .ingress d c s)
    (rel := fun idx => (Parts.family parts0 idx).x.coherence) (x := x) (y := y))

private theorem addressInRaw {a b : (raw0).E}
    (same : (model0).source.g.p.address (SourceNative.putBack u fit h done a) =
      (model0).source.g.p.address (SourceNative.putBack u fit h done b)) :
    (raw0).p.address a = (raw0).p.address b := by
  change (Collate.graph shell0 (cells0).g).p.address ⟨false,.keep (.keep a)⟩ =
    (Collate.graph shell0 (cells0).g).p.address ⟨false,.keep (.keep b)⟩ at same
  have onShell : (shell0).p.address (.keep (.keep a)) = (shell0).p.address (.keep (.keep b)) :=
    eq_of_heq (Sigma.mk.inj same).2
  change some (some ((raw0).p.address a)) = some (some ((raw0).p.address b)) at onShell
  exact Option.some.inj (Option.some.inj onShell)

theorem coherenceIff (i j : (model0).source.g.E)
    (outI : ¬ Definite.Exposed u fit h done i) (outJ : ¬ Definite.Exposed u fit h done j)
    (wi : (model0).source.g.p.access i = .write) (wj : (model0).source.g.p.access j = .write)
    (same : (model0).source.g.p.address i = (model0).source.g.p.address j) :
    (model0).source.g.x.coherence i j ↔ nativeNumber u fit h done i < nativeNumber u fit h done j := by
  obtain ⟨d,c,s,a,rfl⟩ := (Definite.unexposed u fit h done i).mp outI
  obtain ⟨f,k,t,b,rfl⟩ := (Definite.unexposed u fit h done j).mp outJ
  have addr := addressInRaw u fit h done
    (a := ⟨.ingress d c s,a⟩) (b := ⟨.ingress f k t,b⟩) same
  have component : Component.ingress d c s = Component.ingress f k t := congrArg Sigma.fst addr
  obtain ⟨rfl,rfl,rfl⟩ := Component.ingress.inj component
  let g := Parts.family parts0 (.ingress d c s)
  have localAddr : g.p.address a = g.p.address b := eq_of_heq (Sigma.mk.inj addr).2
  exact (ingressCo u fit h done d c s a b).trans
    ((ingressIndex u fit h done d c s).writes a b wi wj localAddr)

theorem readNumber (r : (model0).source.g.E) (outside : ¬ Definite.Exposed u fit h done r)
    (_ : (model0).source.g.p.access r = .read) :
    nativeNumber u fit h done ((model0).source.g.x.readsFrom r) = nativeNumber u fit h done r := by
  obtain ⟨d,c,s,x,rfl⟩ := (Definite.unexposed u fit h done r).mp outside
  change nativeNumber u fit h done ((model0).source.g.x.readsFrom (embed u fit h done d c s x)) =
    nativeNumber u fit h done (embed u fit h done d c s x)
  rw [ingressReadsFrom u fit h done d c s x]
  exact (ingressIndex u fit h done d c s).fromWrite x

theorem nativeNumbering :
    ∃ N : (model0).source.g.E → Nat,
      (∀ i j, ¬ Definite.Exposed u fit h done i → ¬ Definite.Exposed u fit h done j →
        (model0).source.g.p.access i = .write → (model0).source.g.p.access j = .write → (model0).source.g.p.address i = (model0).source.g.p.address j →
        ((model0).source.g.x.coherence i j ↔ N i < N j)) ∧
      (∀ r, ¬ Definite.Exposed u fit h done r → (model0).source.g.p.access r = .read → N ((model0).source.g.x.readsFrom r) = N r) :=
  ⟨nativeNumber u fit h done, coherenceIff u fit h done, readNumber u fit h done⟩

#assert_proof_axioms onWriter
#assert_proof_axioms memoryIndex
#assert_proof_axioms generatedIndex
#assert_proof_axioms repackNumber
#assert_proof_axioms atIngress
#assert_proof_axioms atIngressOld
#assert_proof_axioms atIngressPut
#assert_proof_axioms atIngressTake
#assert_proof_axioms ingressReadsFrom
#assert_proof_axioms ingressCo
#assert_proof_axioms addressInRaw
#assert_proof_axioms coherenceIff
#assert_proof_axioms readNumber
#assert_proof_axioms nativeNumbering

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteIndex
