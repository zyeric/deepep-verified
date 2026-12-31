import EVByteDrop

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
open CommVerify.EventGraph
variable {E A V : Type} {P : Program E A V} {X Z : Execution E V}
    {quiet : E → Prop} {N : E → Nat} {a b r s w : E}

/-- A genuine quiet read always gives one removable equal-ticket edge. -/
theorem sourceCover (d : Data P X quiet N) (qr : quiet r) (rd : P.access r=.read) :
    Cover P quiet N (X.readsFrom r) r := by
  refine ⟨commLocal d qr (.readsFrom rd),?_⟩
  rintro ⟨m,first,last⟩
  have same := d.rf r qr rd
  rcases first.order with lt|⟨eq,_,read⟩
  · rcases last.order with gt|⟨atR,_,_⟩ <;> omega
  · rcases last.order with gt|⟨_,write,_⟩
    · omega
    · cases read.symm.trans write

abbrev omitSource (P : Program E A V) (X : Execution E V)
    (quiet : E → Prop) (N : E → Nat) (r : E) :=
  eraseCovers P X quiet N (fun i j => i=X.readsFrom r ∧ j=r)

theorem omitCause (d : Data P X quiet N) (qr : quiet r) (rd : P.access r=.read) :
    (omitSource P X quiet N r).cause a b ↔
    (extend P X quiet N).cause a b ∧ ¬(a=X.readsFrom r ∧ b=r) := by
  constructor
  · intro edge
    refine ⟨edge.1,?_⟩
    rintro ⟨rfl,rfl⟩
    exact edge.2 ⟨sourceCover d qr rd,rfl,rfl⟩
  · exact fun h => ⟨h.1,fun del => h.2 del.2⟩

def Prev (X : Execution E V) (w s : E) :=
  X.coherence w s ∧ ¬ ∃ i, X.coherence w i ∧ X.coherence i s

/-- The set of events need not be finite. The natural ticket of the
    original writer bounds the number of strict increases below it. -/
theorem predecessor (d : Data P X quiet N) (qs : quiet s)
    (prior : X.coherence w s) : ∃ i, Prev X i s := by
  have aux (k : Nat) : ∀ i, X.coherence i s → N s-N i≤k → ∃ j, Prev X j s := by
    induction k with
    | zero =>
      intro i edge bound
      have lt := ((d.co i s qs).mp edge).2.2.2
      omega
    | succ k ih =>
      intro i edge bound
      by_cases middle : ∃ j, X.coherence i j ∧ X.coherence j s
      · obtain ⟨j,ij,js⟩ := middle
        have qj := (d.closed _ _ (d.ok.coherenceTyped js).2.2).mpr qs
        have lt := ((d.co i j qj).mp ij).2.2.2
        have upper := ((d.co j s qs).mp js).2.2.2
        exact ih j js (by omega)
      · exact ⟨i,edge,middle⟩
  exact aux (N s-N w) w prior (Nat.le_refl _)

noncomputable def redirect (P : Program E A V) (Z : Execution E V) (r w : E) :
    Execution E V := by
  classical
  exact { Z with
    readsFrom := fun i => if i=r then w else Z.readsFrom i
    readValue := fun i => if i=r then P.writeValue w else Z.readValue i }

theorem redirected (P : Program E A V) (Z : Execution E V) (r w : E) :
    (redirect P Z r w).readsFrom r=w ∧ (redirect P Z r w).readValue r=P.writeValue w := by
  simp [redirect]

theorem elsewhere (P : Program E A V) (Z : Execution E V) (r w i : E) (away : i≠r) :
    (redirect P Z r w).readsFrom i=Z.readsFrom i ∧
    (redirect P Z r w).readValue i=Z.readValue i := by
  simp [redirect,away]

/-- Either an earlier source or an unordered source for a plain read.
    In both cases any direct release/acquire obligation is respected. -/
theorem redirectUnder (ok : Consistent P Z) (wr : P.access w=.write)
    (loc : P.address w=P.address r) (permit : Z.cause w r ∨ (¬P.acquire r ∧ ¬Z.cause r w))
    (clear : ∀ i, Z.coherence w i → ¬Z.cause i r) :
    Consistent P (redirect P Z r w) := by
  have atR := redirected P Z r w
  have typed (i : E) (rd : P.access i=.read) :
      P.access ((redirect P Z r w).readsFrom i)=.write ∧
      P.address ((redirect P Z r w).readsFrom i)=P.address i ∧
      (redirect P Z r w).readValue i=P.writeValue ((redirect P Z r w).readsFrom i) := by
    by_cases eq : i=r
    · subst i
      rw [atR.1,atR.2]
      exact ⟨wr,loc,rfl⟩
    · have keep := elsewhere P Z r w i eq
      rw [keep.1,keep.2]
      exact ⟨ok.rfIsWrite rd,ok.rfSameAddress rd,ok.valueAgreement rd⟩
  refine ⟨fun rd => (typed _ rd).1,fun rd => (typed _ rd).2.1,
    fun rd => (typed _ rd).2.2,ok.programOrderCausal,?_,ok.causeTrans,ok.causeIrrefl,
    ok.coherenceTyped,ok.coherenceTrans,ok.coherenceIrrefl,ok.coherenceTotal,
    ok.causalWritesCoherent,ok.initializationCoherent,?_⟩
  · intro i rd rel acq sc
    change Z.cause ((redirect P Z r w).readsFrom i) i
    by_cases eq : i=r
    · subst i
      rw [atR.1]
      exact permit.elim id (fun p0 => False.elim (p0.1 acq))
    · rw [(elsewhere P Z r w i eq).1] at rel sc ⊢
      exact ok.directSyncCausal rd rel acq sc
  · intro i j edge rev
    cases rev with
    | readsFrom rd =>
      change Z.cause i ((redirect P Z r w).readsFrom i) at edge
      by_cases eq : i=r
      · subst i
        rw [atR.1] at edge
        exact permit.elim (fun before => ok.causeIrrefl r (ok.causeTrans edge before)) (fun p0 => p0.2 edge)
      · rw [(elsewhere P Z r w i eq).1] at edge
        exact ok.noFutureSource rd edge rfl
    | fromRead rd later =>
      change Z.coherence ((redirect P Z r w).readsFrom j) i at later
      by_cases eq : j=r
      · subst j
        rw [atR.1] at later
        exact clear i later edge
      · rw [(elsewhere P Z r w j eq).1] at later
        exact ok.noOlderSource rd edge later

theorem redirectValid (ok : Consistent P Z) (wr : P.access w=.write)
    (loc : P.address w=P.address r) (before : Z.cause w r)
    (clear : ∀ i, Z.coherence w i → ¬Z.cause i r) :
    Consistent P (redirect P Z r w) := redirectUnder ok wr loc (.inl before) clear

noncomputable abbrev changed (P : Program E A V) (X : Execution E V) (quiet : E → Prop)
    (N : E → Nat) (r w : E) :=
  redirect P (omitSource P X quiet N r) r w

theorem changeValid (d : Data P X quiet N) (qr : quiet r) (rd : P.access r=.read)
    (prev : Prev X w (X.readsFrom r)) : Consistent P (changed P X quiet N r w) := by
  have ok : Consistent P (omitSource P X quiet N r) := eraseConsistent d _
  have source := sourceCover d qr rd
  obtain ⟨wr,ws,addr⟩ := d.ok.coherenceTyped prev.1
  apply redirectValid ok wr (addr.trans (d.ok.rfSameAddress rd))
  · apply (omitCause d qr rd).mpr
    refine ⟨added ((coLocal d source.1.left prev.1).trans source.1),?_⟩
    rintro ⟨eq,_⟩
    subst w
    exact d.ok.coherenceIrrefl _ prev.1
  · intro i later edge
    obtain ⟨_,wi,atI⟩ := d.ok.coherenceTyped (show X.coherence w i from later)
    have ne : i≠X.readsFrom r := fun eq => ((omitCause d qr rd).mp edge).2 ⟨eq,rfl⟩
    rcases d.ok.coherenceTotal wi ws (atI.symm.trans addr) ne with earlier|newer
    · exact prev.2 ⟨i,later,earlier⟩
    · exact ok.noOlderSource rd edge newer

#assert_proof_axioms sourceCover
#assert_proof_axioms omitCause
#assert_proof_axioms predecessor
#assert_proof_axioms redirected
#assert_proof_axioms elsewhere
#assert_proof_axioms redirectUnder
#assert_proof_axioms redirectValid
#assert_proof_axioms changeValid
#print axioms changeValid
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteTighten
