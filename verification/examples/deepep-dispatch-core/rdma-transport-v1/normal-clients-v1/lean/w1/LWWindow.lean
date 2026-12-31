import LWOpenLaw
import W2PlusExample
import W2PlusObserve
import W2PlusRails

/-! Connect the actual early-stop result with the sparse reference.
The selected device graph and its completion cut are kept fixed. A
distinct strengthening of relations is stated as such, not as a
second value of Supplied derived from the old assumptions. -/
namespace Q1.Progress.Output.Dispatch.Late.PrefixData
open CommVerify.DeepEP.Normal (F Use XWord)
open CommVerify.EventGraph (Program Execution Consistent)
open _root_.W2.Stream (Posting Event issuedRow endedRow fetch load pull stage take)
open _root_.W2.Mask (program execution Family)
open Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 65536
set_option maxHeartbeats 13800000

variable {B : Launch} {v : Pair.Trace B} {m n : Nat} {u : DLayout.SharedInput B}
  {fit : ∀ d, Output.Evening.Fits B d} {h : Provider v n} {done : v.Finished n}
  (z : Supplied u fit h done)

def BeforeHost :=
  ∀ k, ∀ p : Posting v, ∀ X : Execution (Event p) Nat,
    Consistent (_root_.W2.Stream.prefixAt u.bytes h.cold p k) X →
    ∀ d, ∀ x : Direct.Row v d n, ∀ t, ∀ l : EveningC.At x t,
      let e := endedRow x l
      let i := issuedRow x
      let P := program z.source.g.p (W2.Full.prefixAt z k)
      let Y := execution z.source.g.x (W2.Full.prefixAt z k)
      let r := z.source.m d
      (t.copy < k → ∀ f : F,
        W2.Full.ReadAt z k (r.read x (.rdma f)) (X.readValue (load p i f)) ∧
        W2.Full.ReadAt z k (z.source.read d x f) (X.readValue (pull p i f)) ∧
        Y.readsFrom (z.source.read d x f) = z.source.write d x f) ∧
      (t.finish < k → ∀ op : Use, ∀ b : XWord, ∀ f : F,
        W2.Full.ReadAt z k (r.read x (.slot op)) (X.readValue (take p e op)) ∧
        W2.Full.ReadAt z k (r.read x (.tile b)) (X.readValue (stage p e b)) ∧
        P.access (r.writer x (.output f)) = .write ∧
        P.writeValue (r.writer x (.output f)) = X.readValue (fetch p e f) ∧
        X.readValue (fetch p e f) = (u.bytes d).value x f)

theorem beforeHost (all : W2.Full.AllCuts z) : BeforeHost z := by
  intro k p X ok d x t l
  exact ⟨fun lt f => W2.Full.loads all ok x l lt f,
    fun lt op b f => W2.Full.atFinish all ok x l lt op b f⟩

def Additional :=
  ∃ X : Execution z.source.g.E Nat, ∃ P : Program z.source.g.E z.source.g.A Nat,
    Consistent z.source.g.p X ∧ Consistent P X ∧
    W2.Full.Rails z X.cause ∧ W2.Full.Rails z P.programOrder ∧
    X.readsFrom = z.source.g.x.readsFrom ∧ X.readValue = z.source.g.x.readValue ∧
    X.coherence = z.source.g.x.coherence ∧
    (∀ i j, z.source.g.p.address i = z.source.g.p.address j →
      (X.cause i j ↔ z.source.g.x.cause i j)) ∧
    Family z.source.g.p X (W2.Full.Combined z) (W2.Full.prefixAt z) ∧
    Family P X (W2.Full.Combined z) (W2.Full.prefixAt z)

def Gate (m : Nat) (z : Supplied u fit h done) :=
  ∀ k, (Online.packed v k = (m,.accepted) ↔ m ≤ k) ∧
    ((∀ i, W2.Full.prefixAt z k i) ↔ Online.packed v k = (m,.accepted)) ∧
    (∀ d r j f, W2.Full.prefixAt z k (z.observers.host d r j f) ↔
      Online.packed v k = (m,.accepted))

structure Selected (m : Nat) (z : Supplied u fit h done) : Prop where
  complete : W2.Full.Complete z
  fitsTime : W2.FitsTime z.source
  family : W2.Full.AllCuts z
  projection : BeforeHost z
  edges : Additional z
  observed : OutputAt z
  entries : Joined m z
  gate : Gate m z
  prefixRows : ∀ k, ∀ other : Pair.Trace B, ∀ init : other.state 0 = Pair.initial B,
    Viability.PairedSame other v k → Backs init k z
  reuse : ∀ k, ∀ p : Provider v k, ∀ stop : v.Finished k,
    Preserved z p stop ∧ Joined m (W2.reindex z p stop)

theorem selected (control : ControlAt v m n) :
    Selected m (W2.Full.fixedGraph u fit h done) := by
  let a := W2.Full.Canon.cells u h.cold n
  let q := W2.Full.fixedGraph u fit h done
  have result := W2.Full.all u fit h done
  have every : W2.Full.AllCuts q := result.2.2.2.1
  refine ⟨result.1,result.2.1,every,beforeHost q every,?_,output q,joined q control.first,?_,
    fun _ _ init same => backs init same q,
    fun _ p stop => ⟨preserved q p stop,joined _ control.first⟩⟩
  · let r := W2.Full.framed fit h done a
    exact ⟨r.x,r.stamp.program,W2.Full.bracketed fit h done a every⟩
  intro k
  have gate := W2.Full.hostGate fit h done a k
  have answer : Online.packed v k = (m,.accepted) ↔ m ≤ k := by
    rw [profile control k]
    by_cases le : m ≤ k
    · simp [le,Nat.min_eq_right le]
    simp [le]
  have ok := (control.exactCuts k).symm.trans answer.symm
  exact ⟨answer,gate.1.trans ok,fun d r j f => (gate.2 d r j f).trans ok⟩

#assert_proof_axioms beforeHost
#assert_proof_axioms selected
#print axioms selected
end Q1.Progress.Output.Dispatch.Late.PrefixData
