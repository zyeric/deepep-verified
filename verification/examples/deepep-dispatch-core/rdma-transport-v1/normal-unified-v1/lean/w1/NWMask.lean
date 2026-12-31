import NWRetag

/-! Pull arbitrary masks along the event bijection. RF closure and
consistency are equivalent. A chronological family on the larger
order additionally needs closure under precisely the extra causes. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.Retag
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Q1.Progress.Evening (Provider)
open _root_.W2.Mask (Past Family exactRestriction)
open W2PO.Sparse.Window (Label)
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

section Transport
variable {g k : Graph} {f : g.E → k.E} {l : g.A → k.A}
    {r : k.E → g.E} (a : Static g k f l)
    (back : ∀ j, f (r j) = j)
    {s : g.E → Prop} {t : k.E → Prop} (aligned : ∀ i, s i ↔ t (f i))

def ValidAt (g : Graph) (s : g.E → Prop) :=
  Consistent (_root_.W2.Mask.program g.p s) (_root_.W2.Mask.execution g.x s)

noncomputable def restrict (g : Graph) (s : g.E → Prop) (ok : ValidAt g s) : Graph :=
  ⟨g.E,g.A,_root_.W2.Mask.program g.p s,_root_.W2.Mask.execution g.x s,ok⟩

def Extra (g k : Graph) (f : g.E → k.E) (s : g.E → Prop) :=
  ∀ i j, k.x.cause (f i) (f j) → ¬ g.x.cause i j → s j → s i

include a back aligned in
theorem valid_iff : ValidAt g s ↔ ValidAt k t := by
  unfold ValidAt
  rw [exactRestriction g.ok,exactRestriction k.ok]
  constructor
  · intro closed j live read
    obtain ⟨i,rfl⟩ : ∃ i, f i = j := ⟨r j,back j⟩
    rw [← a.source]
    exact (aligned _).mp (closed i ((aligned i).mpr live) ((a.access i).trans read))
  intro closed i live read
  apply (aligned _).mpr
  rw [a.source]
  exact closed (f i) ((aligned i).mp live) ((a.access i).symm.trans read)

include a aligned in
theorem staticAt (left : ValidAt g s) (right : ValidAt k t) :
    Static (restrict g s left) (restrict k t right) f l := by
  refine ⟨?_,a.location,a.stores,?_,?_,?_,?_,?_,a.source,a.load,?_,?_,?_⟩
  · intro i
    change (_root_.W2.Mask.program g.p s).access i =
      (_root_.W2.Mask.program k.p t).access (f i)
    by_cases h : s i
    · simp [_root_.W2.Mask.program,h,(aligned i).mp h,a.access]
    have ht : ¬ t (f i) := fun e => h ((aligned i).mpr e)
    simp [_root_.W2.Mask.program,h,ht]
  · exact fun i => and_congr (aligned i) (a.initial i)
  · exact fun i => and_congr (aligned i) (a.release i)
  · exact fun i => and_congr (aligned i) (a.acquire i)
  · exact fun i j => and_congr (aligned i) (and_congr (aligned j) (a.scope i j))
  · exact fun i j => and_congr (aligned i) (and_congr (aligned j) (a.po i j))
  · exact fun i j => and_congr (aligned i) (and_congr (aligned j) (a.coherence i j))
  · exact fun i j e => ⟨(aligned i).mp e.1,(aligned j).mp e.2.1,a.subset i j e.2.2⟩
  exact fun i j loc e => ⟨(aligned i).mpr e.1,(aligned j).mpr e.2.1,a.localBack i j loc e.2.2⟩

include a back aligned in
theorem past_iff : Past k.x t ↔ Past g.x s ∧ Extra g k f s := by
  constructor
  · intro prev
    have move : ∀ i j, k.x.cause (f i) (f j) → s j → s i :=
      fun i j step has => (aligned i).mpr (prev _ _ step ((aligned j).mp has))
    exact ⟨fun i j e => move i j (a.subset i j e),fun i j e _ => move i j e⟩
  rintro ⟨prev,more⟩ i j edge live
  obtain ⟨i,rfl⟩ : ∃ e, f e = i := ⟨r i,back i⟩
  obtain ⟨j,rfl⟩ : ∃ e, f e = j := ⟨r j,back j⟩
  apply (aligned i).mp
  by_cases base : g.x.cause i j
  · exact prev i j base ((aligned j).mpr live)
  exact more i j edge base ((aligned j).mpr live)

include a back in
theorem family_iff {m : g.E → Nat → Prop} {n : k.E → Nat → Prop}
    (marked : ∀ i j, m i j ↔ n (f i) j)
    {s : Nat → g.E → Prop} {t : Nat → k.E → Prop}
    (each : ∀ u i, s u i ↔ t u (f i)) :
    Family k.p k.x n t ↔ Family g.p g.x m s ∧ ∀ u, Extra g k f (s u) := by
  constructor
  · intro cal
    refine ⟨⟨?_,?_,fun u => ((past_iff a back (each u)).mp (cal.past u)).1,
      fun u => (valid_iff a back (each u)).mpr (cal.check u)⟩,
      fun u => ((past_iff a back (each u)).mp (cal.past u)).2⟩
    · exact fun i j ev u => (each u i).trans (cal.exactAt _ _ ((marked i j).mp ev) u)
    exact fun u v le i present =>
      (each v i).mpr (cal.grows u v le _ ((each u i).mp present))
  rintro ⟨cal,more⟩
  refine ⟨?_,?_,fun u => (past_iff a back (each u)).mpr ⟨cal.past u,more u⟩,
    fun u => (valid_iff a back (each u)).mp (cal.check u)⟩
  · intro j w ev u
    obtain ⟨i,rfl⟩ : ∃ i, f i = j := ⟨r j,back j⟩
    exact (each u i).symm.trans (cal.exactAt _ _ ((marked i w).mpr ev) u)
  intro u v le j present
  obtain ⟨i,rfl⟩ : ∃ i, f i = j := ⟨r j,back j⟩
  exact (each v i).mp (cal.grows u v le i ((each u i).mpr present))
end Transport

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider v n} {done : v.Finished n}
    {z x : Supplied u fit h done}

theorem labels {f : z.source.g.E → x.source.g.E} (names : Identified fit h done z x f)
    (inj : ∀ i j, f i = f j → i = j) (i t) :
    W2.Full.Combined z i t ↔ W2.Full.Combined x (f i) t := by
  have liftLabel (b : Label (channels u h done fit)) :
      f (b.event z.placed) = b.event x.placed := by
    rcases b with ⟨d,c,k,row,face⟩
    cases face with
    | hit byte => exact names.2.2.1 d k ⟨c,row.index⟩ byte
    | emit field => exact names.2.1 d c k (.emit row.index field)
  constructor
  · rintro (⟨b,rfl,rfl⟩|⟨d,e,w,ev,op,rfl,rfl⟩)
    · exact .inl ⟨b,liftLabel b,rfl⟩
    exact .inr ⟨d,e,w,ev,op,names.1 d e op,rfl⟩
  rintro (⟨b,id,rfl⟩|⟨d,e,w,ev,op,id,rfl⟩)
  · exact .inl ⟨b,inj _ _ (id.trans (liftLabel b).symm),rfl⟩
  exact .inr ⟨d,e,w,ev,op,inj _ _ (id.trans (names.1 d e op).symm),rfl⟩

def Transport (z x : Supplied u fit h done) :=
  let g := z.source.g
  let k := x.source.g
  ∃ f : g.E → k.E, ∃ l : g.A → k.A, ∃ r : k.E → g.E,
    (∀ i, r (f i) = i) ∧ (∀ j, f (r j) = j) ∧
    Identified fit h done z x f ∧ Static g k f l ∧
    (∀ i t, W2.Full.Combined z i t ↔ W2.Full.Combined x (f i) t) ∧
    (∀ s : g.E → Prop, ∀ t : k.E → Prop, (∀ i, s i ↔ t (f i)) →
      (ValidAt g s ↔ ValidAt k t) ∧
      (Past k.x t ↔ Past g.x s ∧ Extra g k f s) ∧
      ∀ p : ValidAt g s, ∀ q : ValidAt k t, Static (restrict g s p) (restrict k t q) f l) ∧
    (∀ s : Nat → g.E → Prop, ∀ t : Nat → k.E → Prop, (∀ u i, s u i ↔ t u (f i)) →
      (Family k.p k.x (W2.Full.Combined x) t ↔
        Family g.p g.x (W2.Full.Combined z) s ∧ ∀ u, Extra g k f (s u))) ∧
    let m := fun u j => W2.Full.prefixAt z u (r j)
    (∀ u, ValidAt k (m u)) ∧
    (Family k.p k.x (W2.Full.Combined x) m ↔ ∀ u, Extra g k f (W2.Full.prefixAt z u))

theorem transport (eq : Relates fit h done z x) (cal : W2.Full.AllCuts z) :
    Transport z x := by
  obtain ⟨_,f,l,⟨r,left,right⟩,_,a,names⟩ := eq
  have inj : ∀ i j, f i = f j → i = j := fun i j e =>
    (left i).symm.trans ((congrArg r e).trans (left j))
  have marks := labels names inj
  let m := fun u j => W2.Full.prefixAt z u (r j)
  have aligned : ∀ u i, W2.Full.prefixAt z u i ↔ m u (f i) := by
    intro u i
    unfold m
    rw [left]
  refine ⟨f,l,r,left,right,names,a,marks,
    fun _ _ same => ⟨valid_iff a right same,past_iff a right same,staticAt a same⟩,
    fun _ _ same => family_iff a right marks same,
    fun u => (valid_iff a right (aligned u)).mp (cal.family.check u),?_⟩
  exact (family_iff a right marks aligned).trans
    ⟨And.right,fun h => ⟨cal.family,h⟩⟩

#assert_proof_axioms valid_iff
#assert_proof_axioms staticAt
#assert_proof_axioms past_iff
#assert_proof_axioms family_iff
#assert_proof_axioms labels
#assert_proof_axioms transport
#print axioms transport
end Q1.Progress.Output.Dispatch.Late.Night.Retag
