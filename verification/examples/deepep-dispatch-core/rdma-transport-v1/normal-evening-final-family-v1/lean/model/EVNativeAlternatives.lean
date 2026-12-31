import EVNativeSerial

/-! A concrete competing writer on an ingress byte of every selected
visit.  The witness uses the native byte events themselves. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal (Q)
open CommVerify.DeepEP.Normal.Chain (ByteIx Reader)
open Q1.Progress.Evening (Provider)
open Entrance Channel
open Reference (Parts)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

private def ByteChoice {E A : Type} (P : Program E A Nat) (X : Execution E Nat) : Prop :=
  ∃ r w, P.access r = .read ∧ ¬ P.acquire r ∧ P.initializes w ∧ X.coherence w (X.readsFrom r)

section Mem
variable {a : CommVerify.DeepEP.Normal.Chain.Channel}

/-- The metadata byte is active even when this reader has no payload hit. -/
private theorem generatedChoice (h : a.Valid) (c : D) (p : a.Packing) (t : a.Clock)
    (ready : ∀ r, t.Timed c r) (later : Output.Evening.Model.Later t) (prior : D → Nat → Nat)
    (init : Reader → Q.Cell → Nat) (s : D) (i : a.T s) :
    let j := Output.Evening.Model.joint h c p t ready later prior init
    ByteChoice (j.flow.graph s).p (j.flow.graph s).x := by
  let byte : ByteIx := ⟨1536,by decide⟩
  let r : a.Mem s := .take 0 false i byte
  let w : a.Mem s := .old (CommVerify.DeepEP.Normal.Chain.Channel.Mem.address c r)
  refine ⟨r,w,?_,fun h0 => h0,True.intro,⟨rfl,rfl,rfl,Nat.zero_lt_succ i.val⟩⟩
  change (if 1536 ≤ 1536 ∧ 1536 < 1544 then Access.read else Access.other) = .read
  decide

private theorem repackChoice {h : a.Valid} {c : D} {p q : a.Packing}
    (eq : p = q) (j : a.Joint h c p) (s : D)
    (witness : ByteChoice (j.flow.graph s).p (j.flow.graph s).x) :
    let k := Original.changePack eq j
    ByteChoice (k.flow.graph s).p (k.flow.graph s).x := by
  cases eq
  exact witness
end Mem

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

private theorem choiceAt (d c s : D) (i : ((Consumer.plan b0 d).chan c).T s) :
    let g := Parts.family parts0 (.ingress d c s)
    ByteChoice g.p g.x :=
  repackChoice (Original.packing b0 d c) (((Entrance.run b0) d).run c) s
    (generatedChoice ((b0 d).plan.valid c) c ((b0 d).plan.packed c) ((b0 d).clock c)
      ((b0 d).timed c) ((b0 d).later c) (fun _ _ => 0) (fun _ _ => 0) s i)

def CompetingByte (g : Graph) (exposed : g.E → Prop) : Prop :=
  ∃ r w, ¬ exposed r ∧ g.p.access r = .read ∧ ¬ g.p.acquire r ∧
    g.p.initializes w ∧ g.x.coherence w (g.x.readsFrom r) ∧
    ¬ g.x.cause w (g.x.readsFrom r) ∧ ¬ g.x.cause (g.x.readsFrom r) r

/-- No loss of the original coherence pair through either host extension,
the product, or the two final causal extensions. -/
theorem ingressCompetition (d c s : D) (i : ((Consumer.plan b0 d).chan c).T s) :
    CompetingByte (model0).source.g (Exposed u fit h done) := by
  have order := nativeOrder u fit h done
  let g := Parts.family parts0 (.ingress d c s)
  let initial : g.E → (W2PO.Sparse.raw parts0).E := fun e => ⟨.ingress d c s,e⟩
  let put : g.E → (shell0).E := fun e => .keep (.keep (initial e))
  let embed : g.E → (model0).source.g.E := fun e => ⟨false,put e⟩
  obtain ⟨r,w,read0,plain,init,co⟩ := choiceAt u fit h done d c s i
  have old : (W2PO.Sparse.raw parts0).x.coherence (initial w) (initial (g.x.readsFrom r)) :=
    .both co
  have kept : (shell0).x.coherence (put w) (put (g.x.readsFrom r)) := old
  have actual : (model0).source.g.x.coherence (embed w) ((model0).source.g.x.readsFrom (embed r)) := by
    change (Collate.graph shell0 (cells0).g).x.coherence
      ⟨false,put w⟩ ⟨false,put (g.x.readsFrom r)⟩
    exact .both kept
  have out : ∀ e, ¬ Exposed u fit h done (embed e) := fun _ => Nat.lt_irrefl 0
  exact ⟨embed r,embed w,out r,read0,plain,init,actual,
    fun edge => out (g.x.readsFrom r) (order.target _ _ edge),
    fun edge => out r (order.target _ _ edge)⟩

theorem visitCompetition {d : D} (x : Visit v d n) :
    CompetingByte (model0).source.g (Exposed u fit h done) := by
  have control := Provided.ledger (b0 d) (size0 d)
  have walk := DLayout.aligned (u.bytes d) (Provided.layout (b0 d))
    h.cold done.complete control.votes
  obtain ⟨j,_,_⟩ := Capture.locate walk x.row
  exact ingressCompetition u fit h done d j.1 (Capture.origin (Consumer.plan b0 d) j).1
    (Capture.index (Consumer.plan b0 d) j)

theorem alternatives {d : D} (x : Visit v d n) :
    let s := (model0).source.g
    ∃ r w, ¬ Exposed u fit h done r ∧ s.p.access r = .read ∧ s.p.access w = .write ∧
      s.p.address w = s.p.address r ∧ w ≠ s.x.readsFrom r := by
  obtain ⟨r,w,out,rd,_,_,co,_⟩ := visitCompetition u fit h done x
  have ok := (model0).source.g.ok
  have typed := ok.coherenceTyped co
  refine ⟨r,w,out,rd,typed.1,typed.2.2.trans (ok.rfSameAddress rd),?_⟩
  intro eq
  rw [eq] at co
  exact ok.coherenceIrrefl _ co

theorem unrestrictedFails {d : D} (x : Visit v d n) :
    let s := (model0).source.g
    (¬ ∀ i j, s.x.coherence i j → s.x.cause i j) ∧
    (¬ ∀ i j, Communication s.p s.x i j → s.x.cause i j) := by
  obtain ⟨r,w,_,rd,_,_,co,miss,absent⟩ := visitCompetition u fit h done x
  exact ⟨fun all => miss (all _ _ co),fun all => absent (all _ _ (.readsFrom rd))⟩

#assert_proof_axioms generatedChoice
#assert_proof_axioms repackChoice
#assert_proof_axioms choiceAt
#assert_proof_axioms ingressCompetition
#assert_proof_axioms visitCompetition
#assert_proof_axioms alternatives
#assert_proof_axioms unrestrictedFails
#print axioms alternatives
#print axioms unrestrictedFails
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
