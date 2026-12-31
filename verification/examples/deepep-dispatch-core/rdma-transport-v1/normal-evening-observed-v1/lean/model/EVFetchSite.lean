import EVFreeHost

/-! Identify the actual underlying Q.fetch. Its unique initial write
survives the product, both host extensions, the overlay and the join.
No predecessor is inserted at this particular reader. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open CommVerify.DeepEP.Normal (F Q)
open CommVerify.DeepEP.Normal.Chain (Reader)
open Reference (Parts)
open SourceNative
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v} {d : D}

structure FetchSite {E A : Type} (P : Program E A Nat) (r : E) : Prop where
  rd : P.access r = .read
  plain : ¬ P.acquire r
  first : ∀ a, ¬ P.programOrder a r
  zero : ∃ w, P.access w = .write ∧ P.initializes w ∧ P.address w = P.address r ∧
    P.writeValue w = 0 ∧ ∀ i, P.initializes i → P.address i = P.address r → i = w

private theorem unionSite {I : Type} (family : I → Graph) (i : I) {r : (family i).E}
    (old : FetchSite (family i).p r) : FetchSite (Union.p family) ⟨i,r⟩ := by
  obtain ⟨w,wr,init,same,value,only⟩ := old.zero
  refine ⟨old.rd,old.plain,?_,⟨i,w⟩,wr,init,?_,value,?_⟩
  · intro a po
    change Union.Same family (fun j => (family j).p.programOrder) a ⟨i,r⟩ at po
    cases po with
    | both edge => exact old.first _ edge
  · exact congrArg (fun x : (family i).A => (⟨i,x⟩ : Union.A family)) same
  rintro ⟨j,b⟩ actual location
  have ij : j = i := congrArg (fun x : Union.A family => x.1) location
  subst j
  have loc : (family i).p.address b = (family i).p.address r :=
    eq_of_heq (Sigma.mk.inj location).2
  exact congrArg (fun a : (family i).E => (⟨i,a⟩ : Union.E family)) (only b actual loc)

private theorem appendSite {s : Graph} {m : Direct.Map v d n s.E s.A}
    (inv : DHost.Inventory s.p s.x m) {r : s.E} (old : FetchSite s.p r) :
    FetchSite (DHost.Append.graph s inv).p (.keep r) := by
  obtain ⟨w,wr,init,same,value,only⟩ := old.zero
  refine ⟨old.rd,old.plain,?_,.keep w,wr,init,congrArg some same,value,?_⟩
  · intro a po
    cases a with
    | keep i => exact old.first i po
    | _ => exact False.elim po
  intro a actual loc
  cases a with
  | keep i => exact congrArg DHost.Append.Node.keep (only i actual (Option.some.inj loc))
  | _ => exact False.elim actual

private theorem packedZero {a : CommVerify.DeepEP.Normal.Chain.Channel}
    {h0 : a.Valid} {c : D} {p q : a.Packing} (eq : p = q) (j : a.Joint h0 c p)
    (r : Reader) (zero : ∀ cell, (j.v r).initial cell = 0) :
    ∀ cell, ((Original.changePack eq j).v r).initial cell = 0 := by
  cases eq
  exact zero

variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "cells0" => W2.Full.Canon.cells u h.cold n
local notation "b0" => channels u h done fit
local notation "size0" => rings u h done fit
local notation "end0" => Dispatch.atCut h.cold done
local notation "shell0" => W2PO.Sparse.shell b0 (Entrance.run b0) size0 (standard b0) (calls b0) end0
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "initial0" => W2PO.Sparse.initial b0 (Entrance.run b0) size0 (standard b0) (calls b0)
local notation "first0" => DeviceView.inventory end0 initial0 0
local notation "last0" => DeviceView.inventory end0 (DeviceView.add end0 initial0 0) 1

private theorem localFetchSite (d c : D) (r : R) (j : ((Consumer.plan b0 d).q c r).I) (f : F) :
    FetchSite (Parts.family parts0 (.queue d c r)).p (.fetch j f) := by
  let q := (Consumer.plan b0 d).q c r
  let loc := Q.addr (q := q) (.fetch j f)
  refine ⟨rfl,fun h0 => h0,?_,.prior loc,rfl,True.intro,rfl,?_,?_⟩
  · intro i po
    change Q.po (q := q) i (.fetch j f) at po
    cases i <;> exact False.elim po
  · exact packedZero (Original.packing b0 d c) (((Entrance.run b0) d).run c) r
      (fun _ => rfl) loc
  intro i prior same
  cases i with
  | prior a => exact congrArg Q.Ev.prior (show a = loc from same)
  | _ => exact False.elim prior

private theorem nativeFetchSite (d c : D) (r : R) (j : ((Consumer.plan b0 d).q c r).I) (f : F) :
    FetchSite (model0).source.g.p (putBack u fit h done ⟨.queue d c r,.fetch j f⟩) := by
  have base := unionSite (Parts.family parts0) (.queue d c r) (localFetchSite u fit h done d c r j f)
  let one := DeviceView.nextGraph end0 initial0 0
  have shell := appendSite (s := one) last0 (appendSite (s := (W2PO.Sparse.sparse
    (Original.normalized b0 (Entrance.run b0) (standard b0))).graph) first0 base)
  have together := unionSite (Collate.pair shell0 (cells0).g) false shell
  refine ⟨together.rd,together.plain,?_,together.zero⟩
  intro a po
  rcases po with old | ⟨d',x,t,k,_,_,eq⟩
  · exact together.first a old
  have writer := (queueNames model0 x k).2.1.write
  have id0 : putBack u fit h done ⟨.queue d c r,.fetch j f⟩ =
      ((model0).source.m d').writer x (.output k) :=
    eq
  rw [← id0] at writer
  exact (by decide : Access.read ≠ Access.write) (together.rd.symm.trans writer)

/-- An output port reads a host copy after a wait, even for a different
domain or row. The other readers are at tag true. -/
private theorem markedReader (a : Channel.Port v n) :
    let r := a.read (model0).source
    r.1 = true ∨ ∃ b, (model0).source.g.p.programOrder b r := by
  obtain ⟨i,x,t|k⟩ := a
  · cases t with
    | output f =>
      right
      rcases two i with rfl|rfl
      · exact ⟨⟨false,.keep .wait⟩,.inl (.both True.intro)⟩
      exact ⟨⟨false,.wait⟩,.inl (.both True.intro)⟩
    | _ => exact .inl rfl
  exact .inl rfl

theorem queueUnmarked (x : Visit v d n) (f : F) (i : Event p) :
    ¬ Channel.Image p (model0).source i (queueRead model0 x.row f) := by
  obtain ⟨_,_,_,j,_,_,_,eq,_⟩ := queueNames model0 x.row f
  have site : FetchSite (model0).source.g.p (queueRead model0 x.row f) := by
    rw [eq]
    exact nativeFetchSite u fit h done d j.1 x.row.r j.2 f
  have tag : (queueRead model0 x.row f).1 = false := by rw [eq] <;> rfl
  intro im
  obtain ⟨a,id0|id0⟩ := ((Channel.canonicalFixed u fit h done p).range _).mp ⟨i,im⟩
  · have alt := markedReader u fit h done a
    dsimp only at alt
    rw [id0] at alt
    rcases alt with yes | ⟨b,po⟩
    · exact (by decide : true ≠ false) (yes.symm.trans tag)
    exact site.first b po
  have wr := (a.physical (model0).source).1.write
  rw [id0] at wr
  exact (by decide : Access.read ≠ Access.write) (site.rd.symm.trans wr)

theorem queueSite (H : Checks p → (model0).source.g.E) (x : Visit v d n) (f : F) :
    FetchSite (added model0 p (Join.guarded u h.cold p n) H)
      (.inl (queueRead model0 x.row f)) := by
  obtain ⟨_,_,_,j,_,_,_,eq,_⟩ := queueNames model0 x.row f
  have site : FetchSite (model0).source.g.p (queueRead model0 x.row f) := by
    rw [eq]
    exact nativeFetchSite u fit h done d j.1 x.row.r j.2 f
  obtain ⟨w,wr,init,same,value,only⟩ := site.zero
  refine ⟨site.rd,site.plain,?_,.inl w,wr,init,same,value,?_⟩
  · rintro e (native|⟨_,i,_,image,_⟩)
    · cases e with
      | inl a => exact site.first a native
      | inr => exact False.elim native
    exact queueUnmarked u fit h done x f i image
  rintro (a|b) actual loc
  · exact congrArg Sum.inl (only a actual loc)
  exact False.elim actual

#assert_proof_axioms queueUnmarked
#assert_proof_axioms queueSite
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Definite
