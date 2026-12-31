import W2OpenLimit
import ECCombine
import W2Family

/-! An open bank may have a write with no readers, even in the complete
infinite history. The assumptions are lifetime inequalities active operations,
not RF values or acceptance of a later cut. -/
namespace W2.Stream
open CommVerify.EventGraph EveningC.SerialCut W2.Open
variable {W R A E U V : Type}

structure Bank (W R A : Type) where
  addr : W → A
  gen : W → Nat
  word : W → Nat
  put : W → Time
  get : R → Time
  target : R → W
  key : ∀ x y, addr x = addr y → gen x = gen y → x = y
  rank : ∀ x y, addr x = addr y → gen x < gen y → lt (put x) (put y)
  ready : ∀ r, lt (put (target r)) (get r)
  reuse : ∀ r z, addr (target r) = addr z → gen (target r) < gen z → lt (get r) (put z)

namespace Bank
variable (b : Bank W R A)

def ops : Schedule (W ⊕ R) A where
  access := Sum.elim (fun _ => .write) (fun _ => .read)
  addr := Sum.elim b.addr (fun r => b.addr (b.target r))
  value := Sum.elim b.word (fun _ => 0)
  time := Sum.elim b.put b.get
  fromWrite := Sum.elim Sum.inl (fun r => .inl (b.target r))

theorem spans : Intervals b.ops := by
  constructor
  · rintro (i|r) read
    · contradiction
    refine ⟨rfl,rfl,b.ready r,?_⟩
    rintro (w|j) wr eq
    · change b.addr w = b.addr (b.target r) at eq
      rcases Nat.lt_trichotomy (b.gen w) (b.gen (b.target r)) with before|same|after
      · exact .inr (.inl (b.rank _ _ eq before))
      · exact .inl (congrArg Sum.inl (b.key _ _ eq same))
      exact .inr (.inr (b.reuse r w eq.symm after))
    contradiction
  rintro (i|i) (j|j) wi wj eq ne
  · change b.addr i = b.addr j at eq
    rcases Nat.lt_trichotomy (b.gen i) (b.gen j) with before|same|after
    · exact .inl (b.rank _ _ eq before)
    · exact (ne (congrArg Sum.inl (b.key _ _ eq same))).elim
    exact .inr (b.rank _ _ eq.symm after)
  all_goals contradiction
end Bank

theorem pair {s : Schedule E A} {t : Schedule U V}
    (a : Intervals s) (b : Intervals t) : Intervals (combine s t) := by
  constructor
  · rintro (i | j) rd
    · have h := a.spans i rd
      refine ⟨h.writer,congrArg Sum.inl h.alias,h.supply,?_⟩
      rintro (z | z) wr eq
      · exact (h.separated z wr (Sum.inl.inj eq)).imp_left (congrArg Sum.inl)
      contradiction
    · have h := b.spans j rd
      refine ⟨h.writer,congrArg Sum.inr h.alias,h.supply,?_⟩
      rintro (z | z) wr eq
      · contradiction
      exact (h.separated z wr (Sum.inr.inj eq)).imp_left (congrArg Sum.inr)
  rintro (i|i) (j|j) wi wj eq ne
  · exact a.ordered i j wi wj (Sum.inl.inj eq) (fun h => ne (congrArg Sum.inl h))
  · contradiction
  · contradiction
  exact b.ordered i j wi wj (Sum.inr.inj eq) (fun h => ne (congrArg Sum.inr h))

variable (s : Schedule E A)

/-- Keep the actual accesses only. Even in the unbounded carrier an
unissued label has no ordering edges. Time is in doubled Pair ticks. -/
def active (e : E) := s.access e ≠ .other
def byCut (n : Nat) (e : E) := active s e ∧ (s.time e).1 < 2*n
def date (e : E) (t : Nat) := active s e ∧ (s.time e).1 / 2 = t

variable {s} (h : Intervals s)
include h
theorem restriction (n : Nat) :
    Consistent (Mask.program (program s) (byCut s n)) (Mask.execution (execution s) (byCut s n)) := by
  apply (Mask.exactRestriction h.consistent).mpr
  intro r live rd
  have span := h.spans r rd
  refine ⟨show s.access (s.fromWrite r) ≠ .other by rw [span.writer]; decide,?_⟩
  have a := span.supply
  have b := live.2
  change (s.time (s.fromWrite r)).1 < 2*n
  unfold prior lt at a
  omega

theorem family :
    Mask.Family (Mask.program (program s) (active s)) (Mask.execution (execution s) (active s))
      (date s) (byCut s) where
  exactAt := by
    rintro i a ⟨act,rfl⟩ n
    exact ⟨fun h => by have := h.2; omega,fun h => ⟨act,by omega⟩⟩
  grows := by
    rintro m n le i ⟨act,lt⟩
    exact ⟨act,by omega⟩
  past := by
    rintro n i j ⟨a,_,edge⟩ ⟨_,late⟩
    change lt (s.time i) (s.time j) at edge
    unfold lt at edge
    exact ⟨a,by omega⟩
  check := by
    intro n
    have e := Mask.nested (program s) (execution s) (s := byCut s n) (t := active s) (fun _ h => h.1)
    rw [e.1,e.2]
    exact restriction h n

/-- RF is forced for *any* consistent execution of the prefix program,
even without importing the upper execution or its future observations. -/
theorem forcedAt {n : Nat} {X : Execution E Nat} (ok : Consistent (Mask.program (program s)
    (byCut s n)) X) {r : E} (read : s.access r = .read) (live : (s.time r).1 < 2*n) :
    X.readsFrom r = s.fromWrite r ∧ X.readValue r = s.value (s.fromWrite r) := by
  have a : byCut s n r := ⟨by unfold active; rw [read]; decide,live⟩
  have rd := (Mask.rd (P := program s)).mpr ⟨a,read⟩
  have span := h.spans r read
  have src := (restriction h n).rfIsWrite rd
  have b : byCut s n (s.fromWrite r) := (Mask.wr.mp src).1
  have rf : X.readsFrom r = s.fromWrite r := by
    apply ok.readsFromUnique rd (ok.programOrderCausal ⟨b,a,span.supply⟩)
    intro z wr eq
    obtain ⟨c,write⟩ := Mask.wr.mp wr
    rcases span.separated z write eq with same|before|after
    · exact .inl same
    · exact .inr (.inl (ok.causalWritesCoherent wr src (eq.trans span.alias.symm)
        (ok.programOrderCausal ⟨c,b,before⟩)))
    exact .inr (.inr (ok.programOrderCausal ⟨a,c,after⟩))
  exact ⟨rf,(ok.valueAgreement rd).trans (congrArg s.value rf)⟩

#assert_proof_axioms Bank.spans
#assert_proof_axioms pair
#assert_proof_axioms restriction
#assert_proof_axioms family
#assert_proof_axioms forcedAt
end W2.Stream
