import EVIngressLabel

/-! Inverse images are unique as operations, not just as addresses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressLabel

open CommVerify.EventGraph
open _root_.W2.Stream (Posting)
open CommVerify.DeepEP.Normal.Chain (Channel)
open Q1.Progress.Evening (Provider)
open Entrance
open Reference (Parts Component)
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

private theorem repackOne {a : Channel} {valid : a.Valid} {c : D} {p q : a.Packing}
    (eq : p = q) (j : a.Joint valid c p) (s : D) (x y : j.flow.E s)
    (same : ByteIndex.repackEvent eq j s x = ByteIndex.repackEvent eq j s y) : x = y := by
  cases eq
  exact same

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "b0" => channels u h done fit
local notation "parts0" => Original.parts b0 (Entrance.run b0)
local notation "raw0" => W2PO.Sparse.raw parts0
local notation "lift0" => SourceNative.putBack u fit h done

private theorem rawOne (x y : (raw0).E) (same : lift0 x = lift0 y) : x = y := by
  have outer := eq_of_heq (Sigma.mk.inj same).2
  exact DHost.Append.Node.keep.inj (DHost.Append.Node.keep.inj outer)

/-- The final field has distinct constructors for old, put and take.
    The take includes both the reader and the payload flag. -/
abbrev Occurrence := Σ d : D, Σ c : D, Σ s : D, ((Consumer.plan b0 d).chan c).Mem s
local notation "ops0" => Occurrence u fit h done

noncomputable def realize (x : ops0) : (model0).source.g.E :=
  event u fit h done x.1 x.2.1 x.2.2.1 x.2.2.2

local notation "op0" => realize u fit h done
theorem uniqueOperation (x y : ops0) (same : op0 x = op0 y) : x = y := by
  obtain ⟨d,c,s,i⟩ := x
  obtain ⟨f,k,t,j⟩ := y
  have raw := rawOne u fit h done
    ⟨.ingress d c s,ByteIndex.memEvent u fit h done d c s i⟩
    ⟨.ingress f k t,ByteIndex.memEvent u fit h done f k t j⟩ same
  have tag : Component.ingress d c s = Component.ingress f k t := congrArg Sigma.fst raw
  obtain ⟨rfl,rfl,rfl⟩ := Component.ingress.inj tag
  have packed : ByteIndex.memEvent u fit h done d c s i = ByteIndex.memEvent u fit h done d c s j :=
    eq_of_heq (Sigma.mk.inj raw).2
  have equal : i = j :=
    repackOne (Original.packing b0 d c) (((Entrance.run b0) d).run c) s i j packed
  cases equal
  rfl

theorem singleOrigin (e : (model0).source.g.E) :
    ¬ Definite.Exposed u fit h done e ↔
      ∃ x : ops0, op0 x = e ∧ ∀ y : ops0, op0 y = e → y = x := by
  constructor
  · intro out
    obtain ⟨d,c,s,i,eq⟩ := (unexposedIff u fit h done e).mp out
    exact ⟨⟨d,c,s,i⟩,eq.symm,fun y hit =>
      uniqueOperation u fit h done y ⟨d,c,s,i⟩ (hit.trans eq)⟩
  · rintro ⟨⟨d,c,s,i⟩,rfl,_⟩
    exact unexposed u fit h done d c s i

open Channel FieldOrder Join

/-- An operation in this exact carrier is a memory access at this cut
    precisely on the intersection of its live and active masks. -/
theorem accessOnCut (p : Posting v) (H : Checks p → (model0).source.g.E)
    (k : Nat) (x : ops0) :
    let S := Live model0 p k
    let a : Carrier model0 p := .inl (op0 x)
    let P := _root_.W2.Mask.program (added model0 p (Join.guarded u h.cold p n) H) S
    (P.access a = .read ∨ P.access a = .write) ↔ S a ∧ activeAccess x.2.2.2 := by
  intro S a P
  have active := activeIff u fit h done x.1 x.2.1 x.2.2.1 x.2.2.2
  constructor
  · rintro (rd|wr)
    · obtain ⟨live,ok⟩ := _root_.W2.Mask.rd.mp rd
      exact ⟨live,active.mp (.inl ok)⟩
    · obtain ⟨live,ok⟩ := _root_.W2.Mask.wr.mp wr
      exact ⟨live,active.mp (.inr ok)⟩
  rintro ⟨live,ok⟩
  rcases active.mpr ok with rd|wr
  · exact .inl (_root_.W2.Mask.rd.mpr ⟨live,rd⟩)
  · exact .inr (_root_.W2.Mask.wr.mpr ⟨live,wr⟩)

#assert_proof_axioms repackOne
#assert_proof_axioms rawOne
#assert_proof_axioms uniqueOperation
#assert_proof_axioms singleOrigin
#assert_proof_axioms accessOnCut
#print axioms singleOrigin
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressLabel
