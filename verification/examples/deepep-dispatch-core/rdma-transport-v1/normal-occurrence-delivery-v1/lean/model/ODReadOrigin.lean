import ODReference

/-! Invert an actual read at an abstract output address. Its event need not
    have been identified as a host node. A read of initialization is excluded
    explicitly. Equality with the host sample below is equality of values. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel Join
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v t : Pair.Trace B} {m n k : Nat} {d : D} {q : Posting t}
    {cold : v.state 0 = Pair.initial B} {same : Viability.PairedSame v t n}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider t m) (done : t.Finished m)
local notation "model0" => W2.Rise.model u fit h done
variable {H : Checks q → (W2.Rise.model u fit h done).source.g.E}
    {Y : Execution (Carrier (W2.Rise.model u fit h done) q) Nat}
    {Z : Execution (Carrier (W2.Rise.model u fit h done) q ⊕ Pulse.Node) Nat}
local notation "cutP" k:arg => _root_.W2.Mask.program (WireBridge.code model0 q H)
  (WireBridge.slice model0 q k)
local notation "cutX" k:arg => _root_.W2.Mask.execution Z (WireBridge.slice model0 q k)

/-- The address is independent of activity. The destination selects a map,
    and the index is the native row number, not a flattened list offset. -/
theorem hostOutputAddress (k : Nat) (x : Visit t d m) (f : F) :
    (cutP k).address (hostNode (q := q) u fit h done x.row f) =
      .inl (((model0).source.m d).addr (.output x.row.r (number x) f)) := by
  have a := ((model0).observers.ordered d).cell x.row f
  exact congrArg Sum.inl (a.address.trans ((model0).shares d x.row f).symm)

/-- No row witness, token key, expected bits or RF identity in this query. -/
def OutputRead (q : Posting t) (H : Checks q → (model0).source.g.E)
    (Z : Execution (Carrier model0 q ⊕ Pulse.Node) Nat) (k : Nat)
    (d : D) (r : R) (j : Nat) (f : F) (e : Carrier model0 q ⊕ Pulse.Node) :=
  let P := _root_.W2.Mask.program (WireBridge.code model0 q H) (WireBridge.slice model0 q k)
  let X := _root_.W2.Mask.execution Z (WireBridge.slice model0 q k)
  P.access e = .read ∧ P.address e = .inl (((model0).source.m d).addr (.output r j f)) ∧
    ¬ P.initializes (X.readsFrom e)

theorem hostOutputRead (ref : Reference u fit h done same cold q H Y Z) (bound : m ≤ k)
    (x : Visit t d m) (f : F) :
    OutputRead u fit h done q H Z k d x.row.r (number x) f
      (hostNode (q := q) u fit h done x.row f) := by
  have rd := hostRead u fit h done ref bound x f
  refine ⟨rd.read,hostOutputAddress u fit h done (q := q) (H := H) k x f,?_⟩
  intro init
  have bad := (congrArg (cutP k).initializes rd.source).mp init
  exact ((model0).source.bindings d).cells.regular x.row f bad.2

private theorem nativeOrigin (z : Supplied u fit h done) (r : R) (j : Nat) (f : F)
    (w : z.source.g.E) (wr : z.source.g.p.access w = .write)
    (loc : z.source.g.p.address w = (z.source.m d).addr (.output r j f))
    (regular : ¬ z.source.g.p.initializes w) :
    ∃ x : Visit t d m, x.row.r = r ∧ number x = j ∧
      w = (z.source.m d).writer x.row (.output f) ∧
      z.source.g.p.writeValue w = Q1.OccurrenceDelivery.HostSample.readField z d x.row f := by
  have binding := z.source.bindings d
  have mem := binding.cells
  rcases mem.writers r j f w wr loc with init|⟨y,b,eq⟩
  · exact (regular init).elim
  subst w
  obtain ⟨rank,pos,field⟩ := mem.unique y.r r (y.item.row B d y.r) j b f
    (((binding.prefix y).written b).symm.trans loc)
  subst b
  obtain ⟨clock,path⟩ := Q1.Progress.Output.line h.cold y.actual
  have load := binding.ok.valueAgreement (((z.observers.ordered d).cell y f).read)
  exact ⟨⟨y,clock,path⟩,rank,pos,rfl,
    (load.trans (congrArg z.source.g.p.writeValue (Q1.OccurrenceDelivery.HostSample.seen z d y f).source)).symm⟩

private theorem outputWriterOrigin (r : R) (j : Nat) (f : F)
    (w : Carrier model0 q ⊕ Pulse.Node) (wr : (cutP k).access w = .write)
    (loc : (cutP k).address w = .inl (((model0).source.m d).addr (.output r j f)))
    (regular : ¬ (cutP k).initializes w) :
    ∃ x : Visit t d m, x.row.r = r ∧ number x = j ∧
      w = .inl (emitter model0 q x f) ∧
      (cutP k).writeValue w = Q1.OccurrenceDelivery.HostSample.readField model0 d x.row f := by
  obtain ⟨live,write⟩ := _root_.W2.Mask.wr.mp wr
  cases w with
  | inr a => cases loc
  | inl w =>
    cases w with
    | inr i =>
      change CommVerify.EventGraph.Access.read = .write at write
      contradiction
    | inl e =>
      obtain ⟨x,rank,pos,writer,value⟩ := nativeOrigin u fit h done model0 (d := d)
        r j f e write (Sum.inl.inj loc) (fun init => regular ⟨live,init⟩)
      exact ⟨x,rank,pos,congrArg Sum.inl (congrArg Sum.inl writer),value⟩

/-- The address and a noninitial RF source suffice under consistency of
    just this cut. This does not claim an arbitrary reader is a host node,
    or that readsFrom alone gives a cause edge. -/
theorem readOrigin (ok : Consistent (cutP k) (cutX k))
    {r : R} {j : Nat} {f : F} {e : Carrier model0 q ⊕ Pulse.Node}
    (rd : OutputRead u fit h done q H Z k d r j f e) :
    ∃ x : Visit t d m, x.row.r = r ∧ number x = j ∧
      (Output.keys B d r)[j]? = some (originKey x) ∧
      (cutX k).readsFrom e = .inl (emitter model0 q x f) ∧
      (cutX k).readValue e = Q1.OccurrenceDelivery.HostSample.readField model0 d x.row f := by
  obtain ⟨access,addr,regular⟩ := rd
  obtain ⟨x,rank,pos,writer,value⟩ := outputWriterOrigin u fit h done
    (q := q) (H := H) (k := k) (d := d) r j f ((cutX k).readsFrom e)
    (ok.rfIsWrite access) ((ok.rfSameAddress access).trans addr) regular
  have index : (Output.keys B d x.row.r)[number x]? = some (originKey x) :=
    x.row.actual.source
  rw [rank,pos] at index
  exact ⟨x,rank,pos,index,writer,(ok.valueAgreement access).trans value⟩

#assert_proof_axioms hostOutputAddress
#assert_proof_axioms OutputRead
#assert_proof_axioms hostOutputRead
#assert_proof_axioms readOrigin
end
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Open.Occurrence
