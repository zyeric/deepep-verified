import ECFrontier

/-!
An unbounded schedule can be justified from finite cuts with open writers.
Only a read, its source and any one competitor need to occur together.
We impose no liveness condition and no last-cut bound. Only active accesses
must agree on timestamps. The programs need not agree on inactive events.
-/
namespace W2.Open
open EveningC.SerialCut CommVerify.EventGraph

variable {E A : Type} {s : Schedule E A} {f : Nat → Schedule E A}
  {n m : Nat} {i j r : E}

structure Intervals (s : Schedule E A) : Prop where
  spans : ∀ r, s.access r = .read → Span s r
  ordered : ∀ i j, s.access i = .write → s.access j = .write →
    s.addr i = s.addr j → i ≠ j → prior s i j ∨ prior s j i

theorem tailIntervals {mode : E → Access} (h : Tail s mode) :
    Intervals (replace s mode) :=
  ⟨fun _ rd => h.span rd,fun _ _ wi wj eq ne => h.comparable wi wj eq ne⟩

namespace Intervals
variable (h : Intervals s)
include h

theorem consistent : Consistent (program s) (execution s) where
  rfIsWrite rd := (h.spans _ rd).writer
  rfSameAddress rd := (h.spans _ rd).alias
  valueAgreement _ := rfl
  programOrderCausal p := p
  directSyncCausal _ rel := False.elim rel
  causeTrans a b := trans a b
  causeIrrefl i := irrefl (s.time i)
  coherenceTyped co := ⟨co.1,co.2.1,co.2.2.1⟩
  coherenceTrans a b := ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,trans a.2.2.2 b.2.2.2⟩
  coherenceIrrefl i co := irrefl _ co.2.2.2
  coherenceTotal := by
    intro i j wi wj eq ne
    rcases h.ordered i j wi wj eq ne with l|r
    · exact .inl ⟨wi,wj,eq,l⟩
    · exact .inr ⟨wj,wi,Eq.symm eq,r⟩
  causalWritesCoherent wi wj eq p := ⟨wi,wj,eq,p⟩
  initializationCoherent _ _ _ ini := False.elim ini
  noCommunicationCycle := by
    intro i j edge comm
    cases comm with
    | readsFrom rd => exact irrefl _ (trans edge (h.spans _ rd).supply)
    | fromRead rd co =>
      have y := h.spans _ rd
      rcases y.separated i co.2.1 (co.2.2.1.symm.trans y.alias) with same | before | after
      · subst i
        exact irrefl _ co.2.2.2
      · exact irrefl _ (trans before co.2.2.2)
      · exact irrefl _ (trans edge after)

theorem cut (n : Nat) : Intervals (window s n) := by
  constructor
  · intro r rd
    have old := h.spans r (reading.mp rd).1
    exact ⟨retain h.consistent rd,old.alias,old.supply,
      fun z wr addr => old.separated z (writing.mp wr).1 addr⟩
  intro i j wi wj eq ne
  exact h.ordered i j (writing.mp wi).1 (writing.mp wj).1 eq ne

theorem fixed {X : Execution E Nat} (ok : Consistent (program s) X)
    (rd : s.access r = .read) :
    X.readsFrom r = s.fromWrite r ∧ X.readValue r = s.value (s.fromWrite r) := by
  have y := h.spans _ rd
  have src : X.readsFrom r = s.fromWrite r := by
    apply ok.readsFromUnique rd (ok.programOrderCausal y.supply)
    intro z wr addr
    rcases y.separated z wr addr with same | before | after
    · exact .inl same
    · exact .inr (.inl (ok.causalWritesCoherent wr y.writer (Eq.trans addr y.alias.symm)
        (ok.programOrderCausal before)))
    · exact .inr (.inr (ok.programOrderCausal after))
  exact ⟨src,(ok.valueAgreement rd).trans (congrArg s.value src)⟩

end Intervals

/-- The finite programs may change the dummy data of inactive events. -/
structure Projects (s : Schedule E A) (f : Nat → Schedule E A) : Prop where
  active : ∀ n e, (f n).access e = (window s n).access e
  address : ∀ n, (f n).addr = s.addr
  source : ∀ n, (f n).fromWrite = s.fromWrite
  time : ∀ n e, (f n).access e ≠ .other → (f n).time e = s.time e
  value : ∀ n e, (f n).access e = .write → (f n).value e = s.value e
  finite : ∀ n, Intervals (f n)

namespace Projects
variable (h : Projects s f)
include h

theorem prior_iff (hi : (f n).access i ≠ .other) (hj : (f n).access j ≠ .other) :
    prior (f n) i j ↔ prior s i j := by
  unfold prior
  rw [h.time n i hi,h.time n j hj]

theorem old_iff (hi : (f n).access i = .write) (hj : (f n).access j = .write) :
    (execution (f n)).coherence i j ↔ (execution s).coherence i j := by
  have l := hi
  have k := hj
  rw [h.active] at l k
  have wi := (writing.mp l).1
  have wj := (writing.mp k).1
  have edge := h.prior_iff (n := n) (i := i) (j := j) (by rw [hi]; decide) (by rw [hj]; decide)
  simp only [execution,hi,hj,wi,wj,h.address,edge,true_and]

theorem later (le : n ≤ m) (live : (f n).access i ≠ .other) :
    (f m).access i = (f n).access i := by
  rw [h.active] at live
  rw [h.active,h.active]
  simp only [window,replace] at live ⊢
  have t : (s.time i).1 < n := by
    apply Classical.byContradiction
    intro late
    rw [ite_eq_right late] at live
    exact live rfl
  rw [ite_eq_left t,ite_eq_left (Nat.lt_of_lt_of_le t le)]

theorem stable (le : n ≤ m) {X Y : Execution E Nat}
    (one : Consistent (program (f n)) X) (two : Consistent (program (f m)) Y)
    (rd : (f n).access r = .read) :
    (f m).access r = .read ∧ X.readsFrom r = Y.readsFrom r ∧ X.readValue r = Y.readValue r := by
  have next := (h.later (i := r) le (by rw [rd]; decide)).trans rd
  have left := (h.finite n).fixed one rd
  have right := (h.finite m).fixed two next
  have wl := ((h.finite n).spans _ rd).writer
  have wr := ((h.finite m).spans _ next).writer
  rw [h.value n _ wl,h.source] at left
  rw [h.value m _ wr,h.source] at right
  exact ⟨next,left.1.trans right.1.symm,left.2.trans right.2.symm⟩

/-- Coherence and supply lift from some cut containing the two
endpoints. To rule out an arbitrary competing write, enlarge the cut
to include that competitor while keeping the *same* source. -/
theorem limit : Intervals s := by
  have rdAt (r : E) (rd : s.access r = .read) (n : Nat) (lt : (s.time r).1 < n) :
      (f n).access r = .read := by
    rw [h.active]
    exact reading.mpr ⟨rd,lt⟩
  have wrAt (w : E) (wr : s.access w = .write) (n : Nat) (lt : (s.time w).1 < n) :
      (f n).access w = .write := by
    rw [h.active]
    exact writing.mpr ⟨wr,lt⟩
  constructor
  · intro r rd
    let k := (s.time r).1+1
    have seen := rdAt r rd k (Nat.lt_succ_self _)
    have left := (h.finite k).spans r seen
    have wr := left.writer
    have addr := left.alias
    have before := (h.prior_iff (n := k) (i := (f k).fromWrite r) (j := r)
      (by rw [wr]; decide) (by rw [seen]; decide)).mp left.supply
    rw [h.active,h.source] at wr
    rw [h.address,h.source] at addr
    rw [h.source] at before
    refine ⟨(writing.mp wr).1,addr,before,?_⟩
    intro z wz same
    let l := max (s.time r).1 (s.time z).1+1
    have here := rdAt r rd l (Nat.lt_succ_of_le (Nat.le_max_left _ _))
    have there := wrAt z wz l (Nat.lt_succ_of_le (Nat.le_max_right _ _))
    have localSpan := (h.finite l).spans _ here
    have ref := localSpan.writer
    have se : (f l).addr z = (f l).addr r := by rw [h.address]; exact same
    rcases localSpan.separated z there se with yes | earlier | after
    · rw [h.source] at yes
      exact .inl yes
    · have edge := (h.prior_iff (n := l) (i := z) (j := (f l).fromWrite r)
        (by rw [there]; decide) (by rw [ref]; decide)).mp earlier
      rw [h.source] at edge
      exact .inr (.inl edge)
    exact .inr (.inr ((h.prior_iff (n := l) (i := r) (j := z)
      (by rw [here]; decide) (by rw [there]; decide)).mp after))
  intro i j wi wj eq ne
  let l := max (s.time i).1 (s.time j).1+1
  have a := wrAt i wi l (Nat.lt_succ_of_le (Nat.le_max_left _ _))
  have b := wrAt j wj l (Nat.lt_succ_of_le (Nat.le_max_right _ _))
  exact ((h.finite l).ordered i j a b (by rw [h.address]; exact eq) ne).imp
    (h.prior_iff (n := l) (i := i) (j := j) (by rw [a]; decide) (by rw [b]; decide)).mp
    (h.prior_iff (n := l) (i := j) (j := i) (by rw [b]; decide) (by rw [a]; decide)).mp

end Projects

#assert_proof_axioms Intervals.consistent
#assert_proof_axioms Projects.limit
#assert_proof_axioms Projects.stable
#assert_proof_axioms Projects.old_iff
end W2.Open
