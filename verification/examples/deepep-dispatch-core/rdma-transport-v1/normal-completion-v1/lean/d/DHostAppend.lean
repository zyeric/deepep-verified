import DHostFrame

/-! The witness in DHostFrame is not assumed by the readback theorem.
An arbitrary consistent observation of the extended program must import
the completion signal. Existing output coherence suffices, and under
Direct.Binding even that additional hypothesis can be discarded. -/
namespace Q1.Progress.Output.DHost.Append
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph
open Direct (Row Map Bytes Binding)

variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {E A : Type} {a : Bytes B d} {P : Program E A Nat} {X : Execution E Nat}
  {m : Map v d n E A} {Y : Execution (Node E) Nat}

theorem independent (m : Map v d n E A) (x : Row v d n) (f : F) :
    sample (host E) x f ≠ (mapping m).read x (.output f) := by
  intro eq
  contradiction

theorem ackAt (ok : Consistent (program P m) Y) :
    Receipt (program P m) Y .signal .wait 1 := by
  have unique (w : Node E) (wr : (program P m).access w = .write)
      (loc : (program P m).address w = (program P m).address .wait) : w = .signal := by
    rcases writer wr with same|⟨i,rfl,_⟩
    · exact same
    · contradiction
  have rf := unique _ (ok.rfIsWrite (r := .wait) rfl) (ok.rfSameAddress (r := .wait) rfl)
  have seen := ok.valueAgreement (r := .wait) rfl
  rw [rf] at seen
  exact ⟨rfl,seen,fun w wr loc _ => unique w wr loc,True.intro,True.intro,True.intro⟩

theorem readerAt (ok : Consistent (program P m) Y) :
    DHost.Reader (program P m) Y (mapping m) (host E) :=
  receiptReader ok
    (fun x f => ⟨(live P m _ _ f).mpr ⟨x.item,x.actual,rfl⟩,rfl⟩)
    (ackAt ok) (fun _ _ => True.intro) (fun _ _ => True.intro)

theorem coversAt (h : Inventory P X m)
    (preserve : ∀ i j, X.coherence i j → Y.coherence (.keep i) (.keep j))
    (x : Row v d n) (f : F) : Covers (program P m) Y (mapping m) x f := by
  intro w wr loc
  rcases writer wr with rfl|⟨i,rfl,wi⟩
  · contradiction
  · rcases h.cover x f i wi (Option.some.inj loc) with same|old
    · exact .inl (congrArg Node.keep same)
    · exact .inr (preserve _ _ old)

theorem readAt (h : Inventory P X m) (ok : Consistent (program P m) Y)
    (preserve : ∀ i j, X.coherence i j → Y.coherence (.keep i) (.keep j))
    (x : Row v d n) (f : F) :
    Observed (program P m) Y (mapping m) (host E) x f :=
  current ok ((readerAt ok).cell x f) (((readerAt ok).sync x f).cause ok)
    (coversAt h preserve x f)

theorem read (h : Inventory P X m) (x : Row v d n) (f : F) :
    Observed (program P m) (execution P X m) (mapping m) (host E) x f :=
  readAt h (consistent h) (fun _ _ cohere => cohere) x f

theorem plane {t : Direct.Stage} (h : Direct.Plane P m t) :
    Direct.Plane (program P m) (mapping m) t where
  reader := h.reader
  writer := h.writer
  regular := h.regular
  load x := congrArg some (h.load x)
  store x := congrArg some (h.store x)
  cover := by
    intro x w wr same
    rcases Append.writer wr with rfl|⟨i,rfl,wi⟩
    · contradiction
    · rcases h.cover x i wi (Option.some.inj same) with init|⟨y,loc,eq⟩
      · exact .inl init
      · exact .inr ⟨y,loc,congrArg Node.keep eq⟩

theorem memory {cold : v.state 0 = Pair.initial B} (h : Direct.Memory cold P X m) :
    Direct.Memory cold (program P m) (execution P X m) (mapping m) where
  rdma f := plane (h.rdma f)
  slot u := plane (h.slot u)
  tile w := plane (h.tile w)
  fetch := h.fetch
  destination x f := congrArg some (h.destination x f)
  emit := h.emit
  regular := h.regular
  stores := by
    intro x f
    obtain ⟨l,k,pos,loc⟩ := h.stores x f
    exact ⟨l,k,pos,congrArg some loc⟩
  unique r s k t f g eq := h.unique r s k t f g (Option.some.inj eq)
  writers := by
    intro r k f w wr same
    rcases Append.writer wr with rfl|⟨i,rfl,wi⟩
    · contradiction
    · rcases h.writers r k f i wi (Option.some.inj same) with init|⟨y,g,eq⟩
      · exact .inl init
      · exact .inr ⟨y,g,congrArg Node.keep eq⟩

theorem keepLink (m : Map v d n E A) {i j : E} (h : Direct.Link P X i j) :
    Direct.Link (program P m) (execution P X m) (.keep i) (.keep j) := by
  induction h with
  | localOrder edge => exact .localOrder edge
  | @synchronize i s r j lo rd rf rel acq scope hi =>
    exact .synchronize (s := Node.keep s) (r := Node.keep r)
      lo rd (congrArg Node.keep rf) rel acq scope hi
  | trans _ _ left right => exact .trans left right

theorem edges (h : Direct.Edges P X m) :
    Direct.Edges (program P m) (execution P X m) (mapping m) where
  supply x i path t := keepLink m (h.supply x i path t)
  rdma x y i j p q c s slot lt f := keepLink m (h.rdma x y i j p q c s slot lt f)
  nvl x y i j p q c r slot lt u := keepLink m (h.nvl x y i j p q c r slot lt u)
  tile x y i j p q c r lt w := keepLink m (h.tile x y i j p q c r lt w)

theorem operations (h : Direct.Operations P X m a) :
    Direct.Operations (program P m) (execution P X m) (mapping m) a :=
  ⟨h.pack,h.copy,h.fill,h.emit⟩

theorem binding (h : Binding v n a P X m) :
    Binding v n a (program P m) (execution P X m) (mapping m) :=
  ⟨h.cold,consistent (inventory h),memory h.cells,edges h.edges,operations h.operations⟩

theorem reader (h : Binding v n a P X m) :
    DHost.Reader (program P m) (execution P X m) (mapping m) (host E) :=
  readerAt (consistent (inventory h))

/-- For this program, every output competitor is the intended writer or
an initialization. Even an alternative graph need not preserve any of
the old RF, coherence or causal choices to obtain this projection. -/
theorem forced (h : Binding v n a P X m) (ok : Consistent (program P m) Y)
    (x : Row v d n) (f : F) :
    Observed (program P m) Y (mapping m) (host E) x f ∧
      Y.readValue (sample (host E) x f) = a.value x f := by
  have p := h.cells.layout h.ok (h.edges.ordered h.cold h.ok) h.operations (.output f)
  have obs := current ok ((readerAt ok).cell x f) (((readerAt ok).sync x f).cause ok)
    (planeCovers ok (plane p) x)
  have device := (h.prefix x).values
  have used := (h.ok.valueAgreement (h.cells.fetch x f)).trans
    (congrArg P.writeValue (device.source (.output f)))
  exact ⟨obs,obs.value.trans (used.symm.trans (device.output f))⟩

#assert_proof_axioms independent
#assert_proof_axioms ackAt
#assert_proof_axioms readerAt
#assert_proof_axioms coversAt
#assert_proof_axioms readAt
#assert_proof_axioms read
#assert_proof_axioms plane
#assert_proof_axioms memory
#assert_proof_axioms keepLink
#assert_proof_axioms edges
#assert_proof_axioms operations
#assert_proof_axioms binding
#assert_proof_axioms reader
#assert_proof_axioms forced
#print axioms independent
#print axioms ackAt
#print axioms readerAt
#print axioms coversAt
#print axioms readAt
#print axioms read
#print axioms plane
#print axioms memory
#print axioms keepLink
#print axioms edges
#print axioms operations
#print axioms binding
#print axioms reader
#print axioms forced
end Q1.Progress.Output.DHost.Append
