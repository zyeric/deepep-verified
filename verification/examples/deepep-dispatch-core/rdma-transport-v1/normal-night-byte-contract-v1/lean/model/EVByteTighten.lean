import CommVerify.EventGraph
import CommVerify.ProofAudit

/-! A single fixed program, possibly already restricted to a cut. The
    input execution supplies the ticket interpretation. A comparison
    execution need not share its reads-from or coherence relations. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
universe u v w
variable {E : Type u} {A : Type v} {V : Type w}
    {P : Program E A V} {X Z : Execution E V} {quiet : E → Prop} {N : E → Nat}
    {a b c : E}

/-- The source data describe one address-closed family of events. In a
    masked program inactive events can stay in the family as .other. -/
structure Data (P : Program E A V) (X : Execution E V)
    (quiet : E → Prop) (N : E → Nat) : Prop where
  ok : Consistent P X
  closed : ∀ a b, P.address a=P.address b → (quiet a ↔ quiet b)
  silent : ∀ a b, X.cause a b → ¬quiet b
  co : ∀ a b, quiet b → (X.coherence a b ↔
    P.access a=.write ∧ P.access b=.write ∧ P.address a=P.address b ∧ N a<N b)
  rf : ∀ r, quiet r → P.access r=.read → N (X.readsFrom r)=N r

/-- Ticket order uses only the program, the region and the numbering.
    Stores precede reads at the same ticket. Reads with equal tickets
    are not ordered relative to each other. -/
structure Local (P : Program E A V) (quiet : E → Prop) (N : E → Nat)
    (a b : E) : Prop where
  left : quiet a
  right : quiet b
  addr : P.address a=P.address b
  first : P.access a≠.other
  last : P.access b≠.other
  order : N a<N b ∨ N a=N b ∧ P.access a=.write ∧ P.access b=.read

theorem Local.trans (ab : Local P quiet N a b) (bc : Local P quiet N b c) :
    Local P quiet N a c := by
  refine ⟨ab.left,bc.right,ab.addr.trans bc.addr,ab.first,bc.last,.inl ?_⟩
  rcases ab.order with lt|⟨eq,_,rd⟩
  · rcases bc.order with gt|⟨same,_,_⟩
    · exact Nat.lt_trans lt gt
    · rw [←same]
      exact lt
  · rcases bc.order with gt|⟨_,wr,_⟩
    · rw [eq]
      exact gt
    · cases rd.symm.trans wr

theorem Local.irrefl (edge : Local P quiet N a a) : False := by
  rcases edge.order with lt|⟨_,wr,rd⟩
  · exact Nat.lt_irrefl _ lt
  · cases wr.symm.trans rd

/-- Normal form of the transitive closure. No old edge can precede
    a new one because its target would have to be quiet. -/
def extend (P : Program E A V) (X : Execution E V) (quiet : E → Prop) (N : E → Nat) :
    Execution E V :=
  { X with cause := fun a b =>
      Local P quiet N a b ∨ X.cause a b ∨ ∃ m, Local P quiet N a m ∧ X.cause m b }

theorem preserved (P : Program E A V) (X : Execution E V) (quiet : E → Prop) (N : E → Nat) :
    (extend P X quiet N).readsFrom=X.readsFrom ∧
    (extend P X quiet N).readValue=X.readValue ∧
    (extend P X quiet N).coherence=X.coherence := ⟨rfl,rfl,rfl⟩

theorem old (edge : X.cause a b) : (extend P X quiet N).cause a b := .inr (.inl edge)

theorem added (edge : Local P quiet N a b) : (extend P X quiet N).cause a b := .inl edge

theorem atQuiet (d : Data P X quiet N) (qb : quiet b) :
    (extend P X quiet N).cause a b ↔ Local P quiet N a b := by
  refine ⟨?_,added⟩
  rintro (fresh|prior|⟨m,_,tail⟩)
  · exact fresh
  · exact False.elim (d.silent a b prior qb)
  · exact False.elim (d.silent m b tail qb)

theorem outside (qa : ¬quiet a) :
    (extend P X quiet N).cause a b ↔ X.cause a b := by
  refine ⟨?_,old⟩
  rintro (fresh|prior|⟨_,head,_⟩)
  · exact False.elim (qa fresh.left)
  · exact prior
  · exact False.elim (qa head.left)

theorem trans (d : Data P X quiet N)
    (ab : (extend P X quiet N).cause a b) (bc : (extend P X quiet N).cause b c) :
    (extend P X quiet N).cause a c := by
  rcases ab with fresh|prior|⟨m,head,tail⟩
  · rcases bc with fresh'|prior'|⟨z,head',tail'⟩
    · exact added (fresh.trans fresh')
    · exact .inr (.inr ⟨b,fresh,prior'⟩)
    · exact .inr (.inr ⟨z,fresh.trans head',tail'⟩)
  · exact old (d.ok.causeTrans prior ((outside (d.silent a b prior)).mp bc))
  · exact .inr (.inr ⟨m,head,d.ok.causeTrans tail ((outside (d.silent m b tail)).mp bc)⟩)

theorem irrefl (d : Data P X quiet N) (i : E) : ¬(extend P X quiet N).cause i i := by
  intro edge
  by_cases q : quiet i
  · exact ((atQuiet d q).mp edge).irrefl
  · exact d.ok.causeIrrefl i ((outside q).mp edge)

/-- Any transitive comparison relation covering both components contains
    this entire extension. -/
theorem least {R : E → E → Prop} (tr : ∀ i j k, R i j → R j k → R i k)
    (prior : ∀ i j, X.cause i j → R i j)
    (localOrder : ∀ i j, Local P quiet N i j → R i j) :
    ∀ i j, (extend P X quiet N).cause i j → R i j := by
  rintro i j (step|step|⟨m,head,tail⟩)
  · exact localOrder i j step
  · exact prior i j step
  · exact tr i m j (localOrder i m head) (prior m j tail)

theorem coLocal (d : Data P X quiet N) (qb : quiet b) (co : X.coherence a b) :
    Local P quiet N a b := by
  obtain ⟨wa,wb,addr,lt⟩ := (d.co _ _ qb).mp co
  exact ⟨(d.closed a b addr).mpr qb,qb,addr,by simp [wa],by simp [wb],.inl lt⟩

theorem commLocal (d : Data P X quiet N) (qb : quiet b) (edge : Communication P X a b) :
    Local P quiet N a b := by
  cases edge with
  | readsFrom rd =>
    have addr := d.ok.rfSameAddress rd
    have wr := d.ok.rfIsWrite rd
    exact ⟨(d.closed _ _ addr).mpr qb,qb,addr,by simp [wr],by simp [rd],
      .inr ⟨d.rf _ qb rd,wr,rd⟩⟩
  | fromRead rd co =>
    obtain ⟨_,wr,same,lt⟩ := (d.co _ _ qb).mp co
    have addr := (d.ok.rfSameAddress rd).symm.trans same
    have qa := (d.closed _ _ addr).mpr qb
    rw [d.rf _ qa rd] at lt
    exact ⟨qa,qb,addr,by simp [rd],by simp [wr],.inl lt⟩

theorem writes (d : Data P X quiet N) (wa : P.access a=.write) (wb : P.access b=.write)
    (addr : P.address a=P.address b) (edge : (extend P X quiet N).cause a b) :
    X.coherence a b := by
  by_cases q : quiet a
  · have qb := (d.closed _ _ addr).mp q
    rcases ((atQuiet d qb).mp edge).order with lt|⟨_,_,rd⟩
    · exact (d.co a b qb).mpr ⟨wa,wb,addr,lt⟩
    · cases wb.symm.trans rd
  · exact d.ok.causalWritesCoherent wa wb addr ((outside q).mp edge)

theorem acyclic (d : Data P X quiet N) (edge : (extend P X quiet N).cause a b)
    (rev : Communication P X b a) : False := by
  by_cases q : quiet a
  · exact irrefl d a (trans d edge (added (commLocal d q rev)))
  · exact d.ok.noCommunicationCycle ((outside q).mp edge) rev

theorem consistent (d : Data P X quiet N) : Consistent P (extend P X quiet N) := by
  have ok := d.ok
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,ok.valueAgreement,
    fun step => old (ok.programOrderCausal step),
    fun rd rel acq sc => old (ok.directSyncCausal rd rel acq sc),
    fun ab bc => trans d ab bc,irrefl d,ok.coherenceTyped,ok.coherenceTrans,
    ok.coherenceIrrefl,ok.coherenceTotal,fun wa wb addr edge => writes (X:=X) (quiet:=quiet) (N:=N) d wa wb addr edge,
    ok.initializationCoherent,?_⟩
  intro i j edge rev
  apply acyclic d edge
  cases rev with
  | readsFrom rd => exact .readsFrom rd
  | fromRead rd co => exact .fromRead rd co

/-- No coverage of old cause and no equality of reads-from, read values
    or coherence is assumed of Z. Its own consistency supplies candidate
    coverage and rules out both earlier and later writes. -/
theorem readBack (d : Data P X quiet N) (ok : Consistent P Z)
    (cover : ∀ i j, Local P quiet N i j → Z.cause i j) :
    (∀ i j, quiet j → (Z.coherence i j ↔ X.coherence i j)) ∧
    ∀ r, quiet r → P.access r=.read →
      Z.readsFrom r=X.readsFrom r ∧ Z.readValue r=X.readValue r := by
  have forward (i j : E) (q : quiet j) (edge : X.coherence i j) : Z.coherence i j := by
    obtain ⟨wi,wj,addr⟩ := d.ok.coherenceTyped edge
    exact ok.causalWritesCoherent wi wj addr (cover i j (coLocal d q edge))
  constructor
  · intro i j q
    refine ⟨?_,forward i j q⟩
    intro edge
    obtain ⟨wi,wj,addr⟩ := ok.coherenceTyped edge
    have ne : i≠j := by
      intro eq
      subst j
      exact ok.coherenceIrrefl i edge
    rcases d.ok.coherenceTotal wi wj addr ne with earlier|later
    · exact earlier
    have qi := (d.closed _ _ addr).mpr q
    exact False.elim (ok.coherenceIrrefl i (ok.coherenceTrans edge (forward j i qi later)))
  · intro r q rd
    have after := cover _ _ (commLocal d q (.readsFrom rd))
    have src : Z.readsFrom r=X.readsFrom r := by
      apply ok.readsFromUnique rd after
      intro i wi addr
      by_cases same : i=X.readsFrom r
      · exact .inl same
      have atR := d.ok.rfSameAddress rd
      rcases d.ok.coherenceTotal wi (d.ok.rfIsWrite rd) (addr.trans atR.symm) same with prev|next
      · exact .inr (.inl (forward _ _ ((d.closed _ _ atR).mpr q) prev))
      · exact .inr (.inr (cover _ _ (commLocal d ((d.closed _ _ addr).mpr q) (.fromRead rd next))))
    exact ⟨src,(ok.valueAgreement rd).trans
      ((congrArg P.writeValue src).trans (d.ok.valueAgreement rd).symm)⟩

#assert_proof_axioms Local.trans
#assert_proof_axioms Local.irrefl
#assert_proof_axioms preserved
#assert_proof_axioms old
#assert_proof_axioms added
#assert_proof_axioms atQuiet
#assert_proof_axioms outside
#assert_proof_axioms trans
#assert_proof_axioms irrefl
#assert_proof_axioms least
#assert_proof_axioms coLocal
#assert_proof_axioms commLocal
#assert_proof_axioms writes
#assert_proof_axioms acyclic
#assert_proof_axioms consistent
#assert_proof_axioms readBack
#print axioms consistent
#print axioms readBack
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
