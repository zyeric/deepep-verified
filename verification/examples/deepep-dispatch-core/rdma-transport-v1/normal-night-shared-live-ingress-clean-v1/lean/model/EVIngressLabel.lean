import EVByteNumber

/-! Source constructors and active accesses in the original ingress fibers. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressLabel

open CommVerify.EventGraph
open CommVerify.DeepEP.Normal.Chain (ByteIx Channel Reader Walk get)
open CommVerify.DeepEP.Normal.Chain.Channel (Mem)
open Q1.Progress.Evening (Provider)
open Entrance
open Reference (Parts)
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

section Repack
variable {a : Channel} {valid : a.Valid} {c : D} {p q : a.Packing}
    (eq : p = q) (j : a.Joint valid c p) (s : D) (x : j.flow.E s)

private theorem repackAccess :
    ((Original.changePack eq j).flow.graph s).p.access
      (ByteIndex.repackEvent eq j s x) = (j.flow.graph s).p.access x := by
  cases eq
  rfl

private theorem repackInit :
    ((Original.changePack eq j).flow.graph s).p.initializes
      (ByteIndex.repackEvent eq j s x) ↔ (j.flow.graph s).p.initializes x := by
  cases eq
  rfl

private theorem repackAddress :
    ((Original.changePack eq j).flow.graph s).p.address
      (ByteIndex.repackEvent eq j s x) = (j.flow.graph s).p.address x := by
  cases eq
  rfl

private theorem repackRF :
    ((Original.changePack eq j).flow.graph s).x.readsFrom
      (ByteIndex.repackEvent eq j s x) =
        ByteIndex.repackEvent eq j s ((j.flow.graph s).x.readsFrom x) := by
  cases eq
  rfl

private theorem repackSurjective (y : (Original.changePack eq j).flow.E s) :
    ∃ z, ByteIndex.repackEvent eq j s z = y := by
  cases eq
  exact ⟨y,rfl⟩
end Repack

variable {B : Launch} {v : Pair.Trace B} {n : Nat}
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)

local notation "model0" => W2.Rise.model u fit h done
local notation "b0" => channels u h done fit
local notation "parts0" => Original.parts b0 (Entrance.run b0)

noncomputable def event (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) : (model0).source.g.E :=
  ByteIndex.embed u fit h done d c s (ByteIndex.memEvent u fit h done d c s x)

theorem unexposed (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    ¬ Definite.Exposed u fit h done (event u fit h done d c s x) :=
  (Definite.unexposed u fit h done _).mpr
    ⟨d,c,s,ByteIndex.memEvent u fit h done d c s x,rfl⟩

theorem unexposedIff (e : (model0).source.g.E) :
    ¬ Definite.Exposed u fit h done e ↔
      ∃ d c s, ∃ x : (((Consumer.plan b0 d).chan c)).Mem s, e = event u fit h done d c s x := by
  constructor
  · intro out
    obtain ⟨d,c,s,y,ey⟩ := (Definite.unexposed u fit h done e).mp out
    obtain ⟨x,xy⟩ := repackSurjective (Original.packing b0 d c) (((Entrance.run b0) d).run c) s y
    exact ⟨d,c,s,x,ey.trans (congrArg (ByteIndex.embed u fit h done d c s) xy.symm)⟩
  · rintro ⟨d,c,s,x,rfl⟩
    exact unexposed u fit h done d c s x

theorem kind (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    (model0).source.g.p.access (event u fit h done d c s x) = Mem.kind x :=
  repackAccess (Original.packing b0 d c) (((Entrance.run b0) d).run c) s x

theorem initializes (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    (model0).source.g.p.initializes (event u fit h done d c s x) ↔ Mem.initial x :=
  repackInit (Original.packing b0 d c) (((Entrance.run b0) d).run c) s x

theorem initializesIffOld (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    (model0).source.g.p.initializes (event u fit h done d c s x) ↔ ∃ addr, x = .old addr := by
  rw [initializes]
  cases x with
  | old addr => exact ⟨fun _ => ⟨addr,rfl⟩,fun _ => True.intro⟩
  | put i b =>
    refine ⟨False.elim,?_⟩
    rintro ⟨_,e⟩
    cases e
  | take r data i b =>
    refine ⟨False.elim,?_⟩
    rintro ⟨_,e⟩
    cases e

theorem localAddress (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    (Parts.family parts0 (.ingress d c s)).p.address (ByteIndex.memEvent u fit h done d c s x) =
      Mem.address c x :=
  repackAddress (Original.packing b0 d c) (((Entrance.run b0) d).run c) s x

/-- The tagged graph key of an original ingress byte. -/
def addressKey (d c s : D) (z : Nat) : (model0).source.g.A :=
  ⟨false,some (some ⟨.ingress d c s,z⟩)⟩

theorem address (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    (model0).source.g.p.address (event u fit h done d c s x) =
      addressKey u fit h done d c s (Mem.address c x) := by
  change addressKey u fit h done d c s
    ((Parts.family parts0 (.ingress d c s)).p.address (ByteIndex.memEvent u fit h done d c s x)) = _
  rw [localAddress]

theorem addressKeyInj (d c s : D) {i j : Nat}
    (same : addressKey u fit h done d c s i = addressKey u fit h done d c s j) : i = j := by
  have outer := eq_of_heq (Sigma.mk.inj same).2
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj (Option.some.inj outer))).2

theorem sameAddress (d c s : D) (x y : (((Consumer.plan b0 d).chan c)).Mem s) :
    (model0).source.g.p.address (event u fit h done d c s x) =
      (model0).source.g.p.address (event u fit h done d c s y) ↔ Mem.address c x = Mem.address c y := by
  rw [address, address]
  exact ⟨addressKeyInj u fit h done d c s,
    congrArg (addressKey u fit h done d c s)⟩

theorem readsFrom (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    (model0).source.g.x.readsFrom (event u fit h done d c s x) =
      event u fit h done d c s (Mem.fromWrite x) := by
  unfold event
  rw [ByteIndex.ingressReadsFrom]
  exact congrArg (ByteIndex.embed u fit h done d c s)
    (repackRF (Original.packing b0 d c) (((Entrance.run b0) d).run c) s x)

theorem number (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    ByteIndex.nativeNumber u fit h done (event u fit h done d c s x) =
      ByteIndex.memTicket x :=
  ByteIndex.atIngress u fit h done d c s x

theorem putLabel (d c s : D) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    let e := event u fit h done d c s (.put i b)
    (model0).source.g.p.access e = .write ∧ ¬ (model0).source.g.p.initializes e ∧
      ByteIndex.nativeNumber u fit h done e = i.val + 1 ∧
      (model0).source.g.p.address e =
        addressKey u fit h done d c s (Walk.offset c (((Consumer.plan b0 d).chan c)).capacity s i.val + b.val) :=
  ⟨kind u fit h done d c s (.put i b),
    fun init => (initializes u fit h done d c s (.put i b)).mp init,
    number u fit h done d c s (.put i b), address u fit h done d c s (.put i b)⟩

/-- The total source field agrees with the put at the same ticket and byte.
    It becomes a read observation when the access is a read. -/
theorem takeLabel (d c s : D) (r : Reader) (data : Bool)
    (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    let e := event u fit h done d c s (.take r data i b)
    ¬ (model0).source.g.p.initializes e ∧ ByteIndex.nativeNumber u fit h done e = i.val + 1 ∧
      (model0).source.g.p.address e =
        addressKey u fit h done d c s (Walk.offset c (((Consumer.plan b0 d).chan c)).capacity s i.val + b.val) ∧
      (model0).source.g.x.readsFrom e = event u fit h done d c s (.put i b) :=
  ⟨fun init => (initializes u fit h done d c s (.take r data i b)).mp init,
    number u fit h done d c s (.take r data i b), address u fit h done d c s (.take r data i b),
    readsFrom u fit h done d c s (.take r data i b)⟩

theorem takeReads (d c s : D) (r : Reader) (data : Bool)
    (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    (model0).source.g.p.access (event u fit h done d c s (.take r data i b)) = .read ↔
      (((Consumer.plan b0 d).chan c)).needed r s i b data := by
  rw [kind]
  cases data with
  | false =>
    by_cases hit : 1536 ≤ b.val ∧ b.val < 1544 <;> simp [Mem.kind, Channel.needed, hit]
  | true =>
    by_cases hit : (get (((Consumer.plan b0 d).chan c)).p s i.val).mask.testBit r.val = true <;>
      simp [Mem.kind, Channel.needed, hit]

theorem dataRead (d c s : D) (r : Reader) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    (model0).source.g.p.access (event u fit h done d c s (.take r true i b)) = .read ↔
      (get (((Consumer.plan b0 d).chan c)).p s i.val).mask.testBit r.val = true :=
  takeReads u fit h done d c s r true i b

theorem metadataRead (d c s : D) (r : Reader) (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    (model0).source.g.p.access (event u fit h done d c s (.take r false i b)) = .read ↔
      1536 ≤ b.val ∧ b.val < 1544 :=
  takeReads u fit h done d c s r false i b

theorem takeOther (d c s : D) (r : Reader) (data : Bool)
    (i : (((Consumer.plan b0 d).chan c)).T s) (b : ByteIx) :
    (model0).source.g.p.access (event u fit h done d c s (.take r data i b)) = .other ↔
      ¬ (((Consumer.plan b0 d).chan c)).needed r s i b data := by
  rw [kind]
  cases data with
  | false =>
    by_cases hit : 1536 ≤ b.val ∧ b.val < 1544 <;> simp [Mem.kind, Channel.needed, hit]
  | true =>
    by_cases hit : (get (((Consumer.plan b0 d).chan c)).p s i.val).mask.testBit r.val = true <;>
      simp [Mem.kind, Channel.needed, hit]

/-- This predicate refers to accesses of the native reference graph. -/
def activeAccess {a : Channel} {s : D} : a.Mem s → Prop
  | .old _ | .put _ _ => True
  | .take r data i b => a.needed r s i b data

theorem activeIff (d c s : D) (x : (((Consumer.plan b0 d).chan c)).Mem s) :
    ((model0).source.g.p.access (event u fit h done d c s x) = .read ∨
      (model0).source.g.p.access (event u fit h done d c s x) = .write) ↔ activeAccess x := by
  cases x with
  | old addr =>
    rw [kind]
    exact ⟨fun _ => True.intro,fun _ => .inr rfl⟩
  | put i b =>
    rw [kind]
    exact ⟨fun _ => True.intro,fun _ => .inr rfl⟩
  | take r data i b =>
    refine ⟨?_,fun need => .inl ((takeReads u fit h done d c s r data i b).mpr need)⟩
    rintro (read | write)
    · exact (takeReads u fit h done d c s r data i b).mp read
    · exact False.elim (Mem.nw r data i b
        ((kind u fit h done d c s (.take r data i b)).symm.trans write))

private theorem slotByte (d c s : D) (i j : (((Consumer.plan b0 d).chan c)).T s) (b k : ByteIx) :
    Walk.offset c (((Consumer.plan b0 d).chan c)).capacity s i.val + b.val =
      Walk.offset c (((Consumer.plan b0 d).chan c)).capacity s j.val + k.val ↔
        i.val % (((Consumer.plan b0 d).chan c)).capacity = j.val % (((Consumer.plan b0 d).chan c)).capacity ∧ b = k :=
  (Walk.aliases c c s s i.val j.val _ ((Consumer.plan b0 d).valid c).cap b k).trans
    ⟨fun x => x.2.2,fun x => ⟨rfl,rfl,x⟩⟩

theorem putTakeAlias (d c s : D) (i j : (((Consumer.plan b0 d).chan c)).T s) (b k : ByteIx)
    (r : Reader) (data : Bool) :
    (model0).source.g.p.address (event u fit h done d c s (.put i b)) =
      (model0).source.g.p.address (event u fit h done d c s (.take r data j k)) ↔
        i.val % (((Consumer.plan b0 d).chan c)).capacity = j.val % (((Consumer.plan b0 d).chan c)).capacity ∧ b = k :=
  (sameAddress u fit h done d c s (.put i b) (.take r data j k)).trans
    (slotByte u fit h done d c s i j b k)

#assert_proof_axioms unexposedIff
#assert_proof_axioms kind
#assert_proof_axioms initializesIffOld
#assert_proof_axioms localAddress
#assert_proof_axioms address
#assert_proof_axioms sameAddress
#assert_proof_axioms readsFrom
#assert_proof_axioms putLabel
#assert_proof_axioms takeLabel
#assert_proof_axioms dataRead
#assert_proof_axioms metadataRead
#assert_proof_axioms takeOther
#assert_proof_axioms activeIff
#assert_proof_axioms putTakeAlias

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.IngressLabel
