import EVFreeSite

/-! Incoming links to a physical NVL put. A put is neither the emitted
output nor an event of the logical read/write image. The native program
has no incoming direct order at this store. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F Q)
open Reference (Parts)
open SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v} {d : D}

private theorem disjointUnion {I : Type} (family : I → Graph) (i : I) {r : (family i).E}
    (none : ∀ a, ¬ (family i).p.programOrder a r) :
    ∀ a, ¬ (Union.p family).programOrder a ⟨i,r⟩ := by
  intro a po
  change Union.Same family (fun j => (family j).p.programOrder) a ⟨i,r⟩ at po
  cases po with
  | both step => exact none _ step

private theorem disjointHost {s : Graph} {m : Direct.Map v d n s.E s.A}
    (inv : DHost.Inventory s.p s.x m) {r : s.E} (none : ∀ a, ¬ s.p.programOrder a r) :
    ∀ a, ¬ (DHost.Append.graph s inv).p.programOrder a (.keep r) := by
  intro a po
  cases a with
  | keep i => exact none i po
  | _ => exact False.elim po

private def isPut {q : Q} : Q.Ev q → Prop
  | .put .. => True
  | _ => False


variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "sparse0" => W2PO.Sparse.sparse (Original.normalized b0 (Entrance.run b0) (standard b0))
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1
local notation "frame0" => W2.Full.framed fit h done cells0
local notation "base0" f:arg => added model0 p (Join.guarded u h.cold p n) f
local notation "dataP" f:arg => _root_.W2.Mask.program (base0 f) (Live model0 p k)
variable {c : D} {r : R}

private def onPut : Union.E (Parts.family parts0) → Prop
  | ⟨.queue _ _ _,e⟩ => isPut e
  | ⟨.ingress ..,_⟩ => False

theorem noPutOutput (j : ((Consumer.plan b0 d).q c r).I) (f : F)
    {d' : D} (x : Direct.Row v d' n) (k : F) :
    putBack u fit h done ⟨.queue d c r,.put j f⟩ ≠
      ((model0).source.m d').writer x (.output k) := by
  obtain ⟨_,_,_,t,_,_,_,_,out⟩ := queueNames model0 x k
  rw [out]
  intro eq
  have same : (⟨.queue d c r,.put j f⟩ : Union.E (Parts.family parts0)) =
      ⟨.queue d' t.1 x.r,.emit t.2 k⟩ :=
    DHost.Append.Node.keep.inj (DHost.Append.Node.keep.inj (eq_of_heq (Sigma.mk.inj eq).2))
  have yes : onPut u fit h done ⟨.queue d c r,.put j f⟩ := True.intro
  rw [same] at yes
  exact yes

theorem noPutIncoming (j : ((Consumer.plan b0 d).q c r).I) (f : F) :
    ∀ a, ¬ (model0).source.g.p.programOrder a
      (putBack u fit h done ⟨.queue d c r,.put j f⟩) := by
  have blank : ∀ a, ¬ (Parts.family parts0 (.queue d c r)).p.programOrder a (.put j f) := by
    intro a po
    change Q.po (q := (Consumer.plan b0 d).q c r) a (.put j f) at po
    cases a <;> exact False.elim po
  have base := disjointUnion (Parts.family parts0) (.queue d c r) blank
  let one := DeviceView.nextGraph end0 initial0 0
  have shell := disjointHost (s := one) last0
    (disjointHost (s := (sparse0).graph) first0 base)
  have together := disjointUnion (Collate.pair shell0 (cells0).g) false shell
  intro a po
  rcases po with old | ⟨_,x,_,k,_,_,eq⟩
  · exact together a old
  exact noPutOutput u fit h done j f x k eq

theorem noPutImage (j : ((Consumer.plan b0 d).q c r).I) (f : F) (i : Event p) :
    ¬ Channel.Image p (model0).source i (putBack u fit h done ⟨.queue d c r,.put j f⟩) := by
  intro im
  obtain ⟨a,id0|id0⟩ := ((Channel.canonicalFixed u fit h done p).range _).mp ⟨i,im⟩
  · have rd := (a.physical (model0).source).1.read
    rw [id0] at rd
    exact (by decide : Access.write ≠ Access.read) rd
  obtain ⟨e,x,t|g⟩ := a
  · cases t with
    | output k => exact noPutOutput u fit h done j f x.row k id0.symm
    | _ => exact (by decide : true ≠ false) (congrArg (fun b : (model0).source.g.E => b.1) id0)
  exact (by decide : true ≠ false) (congrArg (fun b : (model0).source.g.E => b.1) id0)

theorem noGivenAtPut {H : Checks p → (model0).source.g.E}
    (j : ((Consumer.plan b0 d).q c r).I) (f : F) {a : Carrier model0 p} :
    ¬ Chain (Given (dataP H)) a (.inl (putBack u fit h done ⟨.queue d c r,.put j f⟩)) := by
  have none (e : Carrier model0 p) :
      ¬ Given (dataP H) e (.inl (putBack u fit h done ⟨.queue d c r,.put j f⟩)) := by
    rintro (po|sync)
    · rcases po.2.2 with native|⟨_,i,_,image,_⟩
      · cases e with
        | inl a => exact noPutIncoming u fit h done j f a native
        | inr => exact False.elim native
      exact noPutImage u fit h done j f i image
    exact (by decide : Access.write ≠ Access.read) (_root_.W2.Mask.rd.mp sync.1).2
  intro path
  rcases path.last with step|⟨_,_,step⟩
  · exact none _ step
  exact none _ step

#assert_proof_axioms noPutOutput
#assert_proof_axioms noPutIncoming
#assert_proof_axioms noPutImage
#assert_proof_axioms noGivenAtPut
#print axioms noGivenAtPut
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
