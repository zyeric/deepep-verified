import DLayoutPlan
import O1InverseMerge
import O1InverseTables

/-!
Executable row, key and merge-position lookup against one plan.  A terminal
plan can answer questions about earlier cuts of its own run.  At an earlier
cut the actual consumed window gates success, even for a valid row number.
-/
namespace Q1.Progress.Output.DLayout
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n m : Nat}
  {p : Safe.Plan} {e : Item} {j : p.Event r}

def point (p : Safe.Plan) {r : R} (j : p.Event r) : Point := ⟨j.1,j.2.val⟩

def eventAt (p : Safe.Plan) (r : R) (u : Point) : Option (p.Event r) :=
  if h : u.index < (p.q u.channel r).n then some ⟨u.channel,⟨u.index,h⟩⟩ else none

theorem eventAt_point (j : p.Event r) : eventAt p r (point p j) = some j := by
  rcases j with ⟨c,i⟩
  simp [eventAt,point,i.isLt]

abbrev snapshots (v : Pair.Trace B) (n : Nat) (d : D) (r : R) :=
  fun c => Output.observe v c d r n

def byRow (v : Pair.Trace B) (n : Nat) (d : D) (r : R) (p : Safe.Plan) (k : Nat) :=
  (Inverse.atRow (snapshots v n d r) B d r k).bind (fun x => eventAt p r x.point)

def byKey (v : Pair.Trace B) (n : Nat) (d : D) (r : R) (p : Safe.Plan) (s : S) (t : Nat) :=
  (Inverse.pull (snapshots v n d r) B d r s t).bind (fun x => eventAt p r x.point)

/-- The same actual item, including the copy clock, is obtained from all
three routes.  The source-specific second selection rank in `locate` need
not be the merged position of that item. -/
structure RowLink (v : Pair.Trace B) (n : Nat) (d : D) (r : R) (p : Safe.Plan)
    (e : Item) (j : p.Event r) : Prop where
  actual : Actual v d r n e
  matched : Bridge.Matches B d e p r j
  recover : Output.recover v d r n (point p j) = some e
  atRow : Inverse.atRow (snapshots v n d r) B d r (p.row j) = some e
  pull : Inverse.pull (snapshots v n d r) B d r (p.key j).1 (p.key j).2 = some e
  query : Inverse.query B d r (p.key j).1 (p.key j).2 = some (p.row j)
  locate : Inverse.locate B d r (p.key j).1 (p.key j).2 = some (Inverse.indices B d r e)

private theorem pointEq (h : Bridge.Matches B d e p r j) : e.point = point p j := by
  change Point.mk e.point.channel e.point.index = Point.mk j.1 j.2.val
  rw [h.1,h.2.1]

theorem rowLink (cold : v.state 0 = Pair.initial B) (x : Actual v d r n e)
    (m : Bridge.Matches B d e p r j) : RowLink v n d r p e j := by
  have snap : ∀ c, snapshots v n d r c = Output.observe v c d r n := fun _ => rfl
  refine ⟨x,m,(recover_iff cold).mpr ⟨x,pointEq m⟩,
    (Inverse.atRow_iff cold snap).mpr ⟨x,m.2.2.2.2⟩,
    (Inverse.pull_iff cold snap).mpr ⟨x,m.2.2.2.1⟩,?_,?_⟩
  · rw [← m.2.2.2.1,← m.2.2.2.2]
    exact Inverse.query_iff.mpr x.source
  · rw [← m.2.2.2.1]
    exact Inverse.actual x

theorem RowLink.event (h : RowLink v n d r p e j) : eventAt p r e.point = some j := by
  rw [pointEq h.matched,eventAt_point]

theorem fromItem (h : Bridge.Aligned v n d p r) (x : Actual v d r n e) :
    ∃ j : p.Event r, RowLink v n d r p e j ∧ ∀ k, RowLink v n d r p e k → k = j := by
  obtain ⟨j,z,unique⟩ := h.forward x
  exact ⟨j,rowLink h.cold x z,fun k u => unique k u.matched⟩

theorem fromEvent (h : Bridge.Aligned v n d p r) (j : p.Event r) :
    ∃ e, RowLink v n d r p e j ∧ ∀ f, RowLink v n d r p f j → f = e := by
  obtain ⟨e,x,z,unique⟩ := h.backward j
  exact ⟨e,rowLink h.cold x z,fun f u => unique f u.actual u.matched⟩

private theorem atCut (h : Bridge.Aligned v n d p r) (le : m ≤ n) (j : p.Event r)
    (sel : Option Item) (test : Item → Prop) (P : p.Event r → Prop)
    (ok : ∀ e, sel = some e ↔ Actual v d r m e ∧ test e)
    (translate : ∀ e k, RowLink v n d r p e k → (test e ↔ P k)) :
    sel.bind (fun x => eventAt p r x.point) = some j ↔
      P j ∧ Consumed v d r m (point p j) := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨f,eq,atJ⟩
    obtain ⟨x,yes⟩ := (ok f).mp eq
    have final : Actual v d r n f := ⟨x.member,x.locate,x.action,
      Nat.lt_of_lt_of_le x.consumed (takenMono _ _ _ _ _ le)⟩
    obtain ⟨k,z,_⟩ := fromItem h final
    have same : k = j := Option.some.inj (z.event.symm.trans atJ)
    subst k
    exact ⟨(translate f j z).mp yes,by rw [← pointEq z.matched]; exact x.consumed⟩
  · rintro ⟨yes,takenAt⟩
    obtain ⟨f,z,_⟩ := fromEvent h j
    have x := z.actual
    have earlier : Actual v d r m f :=
      ⟨x.member,x.locate,x.action,by rw [pointEq z.matched]; exact takenAt⟩
    exact ⟨f,(ok f).mpr ⟨earlier,(translate f j z).mpr yes⟩,z.event⟩

theorem prefixRow (h : Bridge.Aligned v n d p r) (le : m ≤ n) (k : Nat) (j : p.Event r) :
    byRow v m d r p k = some j ↔ p.row j = k ∧ Consumed v d r m (point p j) :=
  atCut h le j (Inverse.atRow (snapshots v m d r) B d r k) (fun x => x.row B d r = k)
    (fun i => p.row i = k)
    (fun _ => Inverse.atRow_iff h.cold (fun _ => rfl))
    (fun _ _ z => by rw [z.matched.2.2.2.2])

theorem prefixKey (h : Bridge.Aligned v n d p r) (le : m ≤ n)
    (s : S) (t : Nat) (j : p.Event r) :
    byKey v m d r p s t = some j ↔ p.key j = (s,t) ∧ Consumed v d r m (point p j) :=
  atCut h le j (Inverse.pull (snapshots v m d r) B d r s t) (fun x => x.key B = (s,t))
    (fun i => p.key i = (s,t))
    (fun _ => Inverse.pull_iff h.cold (fun _ => rfl))
    (fun _ _ z => by rw [z.matched.2.2.2.1])

private theorem present (h : Bridge.Aligned v n d p r) (j : p.Event r) :
    Consumed v d r n (point p j) :=
  Nat.lt_of_lt_of_eq j.2.isLt (h.bound j.1).symm

theorem byRow_iff (h : Bridge.Aligned v n d p r) (k : Nat) (j : p.Event r) :
    byRow v n d r p k = some j ↔ p.row j = k := by
  rw [prefixRow h (Nat.le_refl n),and_iff_left (present h j)]

theorem byKey_iff (h : Bridge.Aligned v n d p r) (s : S) (t : Nat) (j : p.Event r) :
    byKey v n d r p s t = some j ↔ p.key j = (s,t) := by
  rw [prefixKey h (Nat.le_refl n),and_iff_left (present h j)]

theorem byRow_none (h : Bridge.Aligned v n d p r) (k : Nat) :
    byRow v n d r p k = none ↔ p.size r ≤ k := by
  constructor
  · intro no
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨i,eq⟩ := (p.range r k).mp lt
    have got := (byRow_iff h k i).mpr eq
    rw [no] at got
    contradiction
  · intro le
    cases got : byRow v n d r p k with
    | none => rfl
    | some i =>
      have lt := (p.range r k).mpr ⟨i,(byRow_iff h k i).mp got⟩
      exact (Nat.not_lt_of_ge le lt).elim

theorem byKey_none (h : Bridge.Aligned v n d p r) (s : S) (t : Nat) :
    byKey v n d r p s t = none ↔ ¬ wants B d r s t := by
  constructor
  · intro no yes
    obtain ⟨i,eq,_⟩ := (p.once r s t).mp ((h.input.selects r s t).mp yes)
    have got := (byKey_iff h s t i).mpr eq
    rw [no] at got
    contradiction
  · intro no
    unfold byKey Inverse.pull
    rw [Inverse.miss no]
    rfl

/-- At the chosen cutoff the item/event relation is bijective.  The same
plan also answers lookups at every earlier point of this particular run. -/
structure Index (v : Pair.Trace B) (n : Nat) (d : D) (r : R) (p : Safe.Plan) : Prop where
  aligned : Bridge.Aligned v n d p r
  items : ∀ e, Actual v d r n e →
    ∃ j : p.Event r, RowLink v n d r p e j ∧ ∀ k, RowLink v n d r p e k → k = j
  events : ∀ j : p.Event r, ∃ e, RowLink v n d r p e j ∧
    ∀ f, RowLink v n d r p f j → f = e
  rows : ∀ m, m ≤ n → ∀ k (j : p.Event r),
    byRow v m d r p k = some j ↔ p.row j = k ∧ Consumed v d r m (point p j)
  keys : ∀ m, m ≤ n → ∀ s t (j : p.Event r),
    byKey v m d r p s t = some j ↔ p.key j = (s,t) ∧ Consumed v d r m (point p j)
  invalid : ∀ k, byRow v n d r p k = none ↔ p.size r ≤ k
  absent : ∀ s t, byKey v n d r p s t = none ↔ ¬ wants B d r s t

theorem index (h : Bridge.Aligned v n d p r) : Index v n d r p :=
  ⟨h,fun _ => fromItem h,fromEvent h,fun _ => prefixRow h,fun _ => prefixKey h,
    byRow_none h,byKey_none h⟩

theorem both {ch : D → D → Chain.Channel} (a : ∀ d, Direct.Bytes B d)
    (h : ∀ d, Channels B d (ch d)) (cold : v.state 0 = Pair.initial B)
    (done : Done v n) (logs : ∀ d, Logged v n d (ch d)) :
    ∀ d r, Index v n d r (plan (a d) (h d)) :=
  fun d r => index (aligned (a d) (h d) cold done (logs d) r)

#assert_proof_axioms eventAt_point
#assert_proof_axioms rowLink
#assert_proof_axioms RowLink.event
#assert_proof_axioms fromItem
#assert_proof_axioms fromEvent
#assert_proof_axioms prefixRow
#assert_proof_axioms prefixKey
#assert_proof_axioms byRow_iff
#assert_proof_axioms byKey_iff
#assert_proof_axioms byRow_none
#assert_proof_axioms byKey_none
#assert_proof_axioms index
#assert_proof_axioms both
#print axioms rowLink
#print axioms prefixRow
#print axioms prefixKey
#print axioms both
end Q1.Progress.Output.DLayout
