import ECSerialCut

/-! Combinators for projections with disjoint address spaces. The
component clock comparison is preserved. The interleaving still needs
proof of all cross-component links at each application. -/
namespace EveningC.SerialCut
open CommVerify.EventGraph
variable {E A U V I : Type}

def trim (s : Schedule E A) (keep : A → Bool) : Schedule E A :=
  { s with access := fun e => if keep (s.addr e) then s.access e else .other }

theorem Valid.trimmed {s : Schedule E A} (ok : Valid s) (keep : A → Bool) : Valid (trim s keep) := by
  constructor
  · intro i rd
    change (if keep (s.addr i) then s.access i else Access.other) = .read at rd
    split at rd
    · rename_i yes
      have y := ok.reads i rd
      refine ⟨?_,y.alias,y.supply,?_⟩
      · show (if keep (s.addr (s.fromWrite i)) then s.access (s.fromWrite i) else Access.other) = .write
        rw [y.alias,ite_eq_left yes,y.writer]
      intro z write same
      apply y.separated z _ same
      change s.addr z = s.addr i at same
      change (if keep (s.addr z) then s.access z else Access.other) = .write at write
      rwa [same,ite_eq_left yes] at write
    contradiction
  intro i wr
  change (if keep (s.addr i) then s.access i else Access.other) = .write at wr
  split at wr
  · rename_i yes
    obtain ⟨r,rd,rfl⟩ := ok.used i wr
    refine ⟨r,?_,rfl⟩
    rw [(ok.reads r rd).alias] at yes
    change (if keep (s.addr r) then s.access r else Access.other) = .read
    rw [ite_eq_left yes,rd]
  contradiction

def double (t : Time) : Time := (2*t.1,t.2)
theorem twice {i j : Time} (h : lt i j) : lt (double i) (double j) := by
  unfold lt double at *
  omega

def fibers (s : I → Schedule E A) : Schedule (I × E) (I × A) where
  access z := (s z.1).access z.2
  addr z := (z.1,(s z.1).addr z.2)
  value z := (s z.1).value z.2
  time z := double ((s z.1).time z.2)
  fromWrite z := (z.1,(s z.1).fromWrite z.2)

theorem inFibers {s : I → Schedule E A} (h : ∀ i, Valid (s i)) : Valid (fibers s) := by
  constructor
  · rintro ⟨i,u⟩ rd
    have span := (h i).reads u rd
    refine ⟨span.writer,congrArg (Prod.mk i) span.alias,twice span.supply,?_⟩
    rintro ⟨j,v⟩ wr eq
    change (j,(s j).addr v) = (i,(s i).addr u) at eq
    obtain ⟨rfl,alias⟩ := Prod.mk.inj eq
    rcases span.separated v wr alias with same | before | after
    · exact .inl (congrArg (Prod.mk _) same)
    · exact .inr (.inl (twice before))
    · exact .inr (.inr (twice after))
  rintro ⟨i,u⟩ wr
  obtain ⟨r,rd,eq⟩ := (h i).used u wr
  exact ⟨(i,r),rd,congrArg (Prod.mk i) eq⟩

def combine (s : Schedule E A) (t : Schedule U V) : Schedule (E ⊕ U) (A ⊕ V) where
  access := Sum.elim s.access t.access
  addr := Sum.elim (fun x => .inl (s.addr x)) (fun y => .inr (t.addr y))
  value := Sum.elim s.value t.value
  time := Sum.elim s.time t.time
  fromWrite := Sum.elim (fun x => .inl (s.fromWrite x)) (fun y => .inr (t.fromWrite y))

theorem together {s : Schedule E A} {t : Schedule U V} (a : Valid s) (b : Valid t) :
    Valid (combine s t) := by
  constructor
  · rintro (i | j) rd
    · have h := a.reads i rd
      refine ⟨h.writer,congrArg Sum.inl h.alias,h.supply,?_⟩
      rintro (z | z) wr eq
      · exact (h.separated z wr (Sum.inl.inj eq)).imp_left (congrArg Sum.inl)
      contradiction
    · have h := b.reads j rd
      refine ⟨h.writer,congrArg Sum.inr h.alias,h.supply,?_⟩
      rintro (z | z) wr eq
      · contradiction
      exact (h.separated z wr (Sum.inr.inj eq)).imp_left (congrArg Sum.inr)
  rintro (i | j) wr
  · obtain ⟨r,rd,eq⟩ := a.used i wr
    exact ⟨.inl r,rd,congrArg Sum.inl eq⟩
  obtain ⟨r,rd,eq⟩ := b.used j wr
  exact ⟨.inr r,rd,congrArg Sum.inr eq⟩

#print axioms Valid.trimmed
#print axioms inFibers
#print axioms together
end EveningC.SerialCut
