import W2OpenReads
import ECWholeMemory

/-!
Both destination domains use one address-indexed graph. Its active
landing projection agrees with C.Whole.merged at every cut, even when
its event type changes. The host and receiver parts are outside this
projection. Their chronology is *not* inferred from this theorem.
-/
namespace W2.Open.Joint
open Q1.Progress Q1.Progress.Output
open EveningC.SerialCut EveningC.Reuse.Projection EveningC.Whole
open CommVerify.EventGraph (Execution Consistent)
open Landing (graph slice projects)
set_option maxHeartbeats 1000000

theorem productIntervals {I E A : Type} {f : I → Schedule E A}
    (h : ∀ d, Intervals (f d)) : Intervals (fibers f) := by
  constructor
  · rintro ⟨d,x⟩ rd
    have base := (h d).spans x rd
    refine ⟨base.writer,congrArg (Prod.mk d) base.alias,twice base.supply,?_⟩
    rintro ⟨b,y⟩ wr loc
    change (b,(f b).addr y) = (d,(f d).addr x) at loc
    obtain ⟨rfl,eq⟩ := Prod.mk.inj loc
    rcases base.separated y wr eq with same | before | after
    · exact .inl (congrArg (Prod.mk _) same)
    · exact .inr (.inl (twice before))
    · exact .inr (.inr (twice after))
  rintro ⟨d,x⟩ ⟨b,y⟩ wr wt loc ne
  change (d,(f d).addr x) = (b,(f b).addr y) at loc
  obtain ⟨same,eq⟩ := Prod.mk.inj loc
  subst b
  exact ((h d).ordered x y wr wt eq (fun xy => ne (congrArg (Prod.mk d) xy))).imp twice twice

abbrev Index := D × Op
abbrev Place := D × Direct.Cell

variable {B : Launch} {v : Pair.Trace B} {n m : Nat}
  (cold : v.state 0 = Pair.initial B) (a : ∀ d, Direct.Bytes B d)

noncomputable def both (v : Pair.Trace B) (a : ∀ d, Direct.Bytes B d) : Schedule Index Place :=
  fibers (fun d => graph v (a d))

local notation "g" => both v a
local notation "s" => merged cold n a
local notation "k" => window (both v a) (2*n)

theorem visible (i : Index) : (s).access (.inl i) = (k).access i := by
  obtain ⟨d,e⟩ := i
  change (slice v (a d) n).access e = _
  rw [(projects cold (a d)).active]
  change (if ((graph v (a d)).time e).1 < n then (graph v (a d)).access e else .other) =
    (if 2*((graph v (a d)).time e).1 < 2*n then (graph v (a d)).access e else .other)
  have iffTime : 2*((graph v (a d)).time e).1 < 2*n ↔ ((graph v (a d)).time e).1 < n := by
    omega
  simp only [iffTime]

theorem stamped (i : Index) (live : (s).access (.inl i) ≠ .other) :
    (s).time (.inl i) = (g).time i := by
  obtain ⟨d,e⟩ := i
  exact congrArg double ((projects cold (a d)).time n e live)

theorem value (i : Index) (wr : (s).access (.inl i) = .write) :
    (s).value (.inl i) = (g).value i := by
  obtain ⟨d,e⟩ := i
  exact (projects cold (a d)).value n e wr

theorem order (i j : Index)
    (left : (s).access (.inl i) ≠ .other) (right : (s).access (.inl j) ≠ .other) :
    (execution s).cause (.inl i) (.inl j) ↔ (execution g).cause i j := by
  change lt ((s).time (.inl i)) ((s).time (.inl j)) ↔ _
  rw [stamped cold a i left,stamped cold a j right]
  exact Iff.rfl

/-- Coherence matches on the whole event domain after cutting the
union. Inactive endpoints have no coherence relation in either program. -/
theorem coherence (i j : Index) :
    (execution s).coherence (.inl i) (.inl j) ↔ (execution k).coherence i j := by
  constructor
  · rintro ⟨wi,wj,loc,time⟩
    exact ⟨(visible cold a i).symm.trans wi,(visible cold a j).symm.trans wj,
      Sum.inl.inj loc,(order cold a i j (by rw [wi]; decide) (by rw [wj]; decide)).mp time⟩
  rintro ⟨wi,wj,loc,time⟩
  have l := (visible (n := n) cold a i).trans wi
  have h := (visible (n := n) cold a j).trans wj
  exact ⟨l,h,congrArg Sum.inl loc,
    (order cold a i j (by rw [l]; decide) (by rw [h]; decide)).mpr time⟩

theorem covered (i : Index) (z : Ev v n) (wr : (s).access z = .write)
    (loc : (s).addr z = (s).addr (.inl i)) :
    ∃ j : Index, z = .inl j ∧ (k).access j = .write ∧ (g).addr j = (g).addr i := by
  cases z with
  | inl j => exact ⟨j,rfl,(visible cold a j).symm.trans wr,Sum.inl.inj loc⟩
  | inr => contradiction

theorem fixed {X : Execution (Ev v n) Nat} (ok : Consistent (program s) X)
    (i : Index) (rd : (s).access (.inl i) = .read) :
    X.readsFrom (.inl i) = .inl ((g).fromWrite i) ∧
      X.readValue (.inl i) = (execution g).readValue i := by
  obtain ⟨src,val⟩ := allReads (r := .inl i) ok rd
  have wr : (s).access (.inl ((g).fromWrite i)) = .write := by
    rw [← show X.readsFrom (.inl i) = .inl ((g).fromWrite i) from src]
    exact ok.rfIsWrite (r := .inl i) rd
  exact ⟨src,val.trans (value cold a _ wr)⟩

include cold in
theorem consistent :
    Consistent (program g) (execution g) ∧
      ∀ j, Consistent (program (window g j)) (execution (window g j)) := by
  have ints : Intervals g :=
    productIntervals (f := fun d => graph v (a d)) fun d => (projects cold (a d)).limit
  exact ⟨ints.consistent,windowConsistent ints.consistent⟩

/-- This is a relation between separately typed whole programs, with a
single writer key. No equality between unrelated event types is used. -/
theorem persistent (le : n ≤ m)
    {X : Execution (Ev v n) Nat} {Y : Execution (Ev v m) Nat}
    (one : Consistent (program s) X) (two : Consistent (program (merged cold m a)) Y)
    (i : Index) (rd : (s).access (.inl i) = .read) :
    (merged cold m a).access (.inl i) = .read ∧
    X.readsFrom (.inl i) = .inl ((g).fromWrite i) ∧
    Y.readsFrom (.inl i) = .inl ((g).fromWrite i) ∧
    X.readValue (.inl i) = Y.readValue (.inl i) := by
  have start := fixed cold a one i rd
  have later : (merged cold m a).access (.inl i) = .read := by
    rw [visible cold a]
    rw [visible cold a] at rd
    obtain ⟨active,early⟩ := reading.mp rd
    exact reading.mpr ⟨active,Nat.lt_of_lt_of_le early (Nat.mul_le_mul_left _ le)⟩
  have last := fixed cold a two i later
  exact ⟨later,start.1,last.1,start.2.trans last.2.symm⟩

#assert_proof_axioms productIntervals
#assert_proof_axioms covered
#assert_proof_axioms order
#assert_proof_axioms coherence
#assert_proof_axioms fixed
#assert_proof_axioms consistent
#assert_proof_axioms persistent
#print axioms persistent
end W2.Open.Joint
