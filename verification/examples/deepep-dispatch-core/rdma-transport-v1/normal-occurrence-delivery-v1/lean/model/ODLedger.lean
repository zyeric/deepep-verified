import O1InverseMerge

/-! Enumerate rows from consumed ledger entries, at one original cut. -/
namespace Q1.OccurrenceDelivery.Ledger

open Q1.Progress
open Q1.Progress.Output

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem pointOfRead (x : Snapshot) (B : Launch) (d : D) (r : R)
    (p : Point) {e : Item} (read : x.read B d r p = some e) : e.point = p := by
  unfold Snapshot.read at read
  cases mark : (x.entries d r)[p.index]? with
  | none => simp [mark] at read
  | some m =>
    have equal : Mark.entry B d p m = e := by
      simpa only [mark, Option.map_some, Option.some.injEq] using read
    rw [← equal]
    rfl

theorem itemsNodup (x : D → Snapshot) (B : Launch) (d : D) (r : R) :
    (Inverse.items x B d r).Nodup := by
  unfold List.Nodup Inverse.items
  apply List.pairwise_flatMap.mpr
  constructor
  · intro c _
    apply List.pairwise_filterMap.mpr
    refine List.Pairwise.imp ?_ List.nodup_range
    intro i j different e he f hf equal
    have point : (⟨c,i⟩ : Point) = ⟨c,j⟩ :=
      (pointOfRead (x c) B d r ⟨c,i⟩ he).symm.trans
        ((congrArg Item.point equal).trans (pointOfRead (x c) B d r ⟨c,j⟩ hf))
    exact different (congrArg Point.index point)
  · refine List.Pairwise.imp ?_ (List.nodup_finRange 2)
    intro c c' different e he f hf equal
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp he
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hf
    have point : (⟨c,i⟩ : Point) = ⟨c',j⟩ :=
      (pointOfRead (x c) B d r ⟨c,i⟩ hi).symm.trans
        ((congrArg Item.point equal).trans (pointOfRead (x c') B d r ⟨c',j⟩ hj))
    exact different (congrArg Point.channel point)

variable {B : Launch} {v : Pair.Trace B} {n : Nat}

def observedItems (v : Pair.Trace B) (d : D) (r : R) (n : Nat) : List Item :=
  Inverse.items (fun c => observe v c d r n) B d r

theorem memObservedItems (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {e : Item} :
    e ∈ observedItems v d r n ↔ Actual v d r n e :=
  Inverse.member (x:=fun c => observe v c d r n) cold (fun _ => rfl)

theorem observedItemsNodup (v : Pair.Trace B) (d : D) (r : R) (n : Nat) :
    (observedItems v d r n).Nodup :=
  itemsNodup (fun c => observe v c d r n) B d r

theorem observedCountOne (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {e : Item} :
    (observedItems v d r n).count e = 1 ↔ Actual v d r n e := by
  constructor
  · intro count
    have positive : 0 < (observedItems v d r n).count e := by
      simpa only [count] using (show 0 < 1 by decide)
    exact (memObservedItems cold).mp (List.count_pos_iff.mp positive)
  · intro actual
    exact (observedItemsNodup v d r n).count_of_mem ((memObservedItems cold).mpr actual)

theorem observedCountZero (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {e : Item} :
    (observedItems v d r n).count e = 0 ↔ ¬ Actual v d r n e :=
  List.count_eq_zero.trans (not_congr (memObservedItems cold))

theorem pointsNodup (cold : v.state 0 = Pair.initial B) (d : D) (r : R) :
    ((observedItems v d r n).map Item.point).Nodup := by
  unfold List.Nodup
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (observedItemsNodup v d r n)
  intro e f em fm different equal
  have left : Actual v d r n e := (memObservedItems cold).mp em
  have right : Actual v d r n f := (memObservedItems cold).mp fm
  exact different (left.byPoint right equal)

theorem memPoint (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {p : Point} :
    p ∈ (observedItems v d r n).map Item.point ↔ Consumed v d r n p := by
  constructor
  · intro found
    obtain ⟨e,inItems,rfl⟩ := List.mem_map.mp found
    exact ((memObservedItems cold).mp inItems).consumed
  · intro consumed
    obtain ⟨e,actual,equal⟩ := origin cold consumed
    exact List.mem_map.mpr ⟨e,(memObservedItems cold).mpr actual,equal⟩

theorem pointCountOne (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {p : Point} :
    ((observedItems v d r n).map Item.point).count p = 1 ↔ Consumed v d r n p := by
  constructor
  · intro count
    have positive : 0 < ((observedItems v d r n).map Item.point).count p := by
      simpa only [count] using (show 0 < 1 by decide)
    exact (memPoint cold).mp (List.count_pos_iff.mp positive)
  · intro consumed
    exact (pointsNodup cold d r).count_of_mem ((memPoint cold).mpr consumed)

theorem pointCountZero (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {p : Point} :
    ((observedItems v d r n).map Item.point).count p = 0 ↔ ¬ Consumed v d r n p :=
  List.count_eq_zero.trans (not_congr (memPoint cold))

theorem keysNodup (cold : v.state 0 = Pair.initial B) (d : D) (r : R) :
    ((observedItems v d r n).map (Item.key B)).Nodup := by
  unfold List.Nodup
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (observedItemsNodup v d r n)
  intro e f em fm different equal
  have left : Actual v d r n e := (memObservedItems cold).mp em
  have right : Actual v d r n f := (memObservedItems cold).mp fm
  exact different (left.byKey right equal)

theorem keyEligible (cold : v.state 0 = Pair.initial B)
    {d : D} {r : R} {s : S} {t : Nat} :
    (s,t) ∈ (observedItems v d r n).map (Item.key B) → wants B d r s t := by
  intro inKeys
  obtain ⟨e,found,equal⟩ := List.mem_map.mp inKeys
  have live := ((memObservedItems cold).mp found).eligible
  simpa only [equal] using live

theorem memKey (cold : v.state 0 = Pair.initial B) (done : Done v n)
    {d : D} {r : R} {s : S} {t : Nat} :
    (s,t) ∈ (observedItems v d r n).map (Item.key B) ↔ wants B d r s t := by
  refine ⟨keyEligible cold,?_⟩
  intro selected
  obtain ⟨e,actual,equal⟩ := allTokens cold done selected
  exact List.mem_map.mpr ⟨e,(memObservedItems cold).mpr actual,equal⟩

theorem missedKeyZero (cold : v.state 0 = Pair.initial B)
    {d : D} {r : R} {s : S} {t : Nat} (missed : ¬ wants B d r s t) :
    ((observedItems v d r n).map (Item.key B)).count (s,t) = 0 :=
  List.count_eq_zero_of_not_mem (fun found => missed (keyEligible cold found))

theorem keyCountOne (cold : v.state 0 = Pair.initial B) (done : Done v n)
    {d : D} {r : R} {s : S} {t : Nat} :
    ((observedItems v d r n).map (Item.key B)).count (s,t) = 1 ↔ wants B d r s t := by
  constructor
  · intro count
    have positive : 0 < ((observedItems v d r n).map (Item.key B)).count (s,t) := by
      simpa only [count] using (show 0 < 1 by decide)
    exact (memKey cold done).mp (List.count_pos_iff.mp positive)
  · intro selected
    exact (keysNodup cold d r).count_of_mem ((memKey cold done).mpr selected)

theorem keyCountZero (cold : v.state 0 = Pair.initial B) (done : Done v n)
    {d : D} {r : R} {s : S} {t : Nat} :
    ((observedItems v d r n).map (Item.key B)).count (s,t) = 0 ↔ ¬ wants B d r s t :=
  List.count_eq_zero.trans (not_congr (memKey cold done))

theorem keysPerm (cold : v.state 0 = Pair.initial B) (done : Done v n) (d : D) (r : R) :
    List.Perm ((observedItems v d r n).map (Item.key B)) (Output.keys B d r) := by
  apply (List.perm_ext_iff_of_nodup (keysNodup cold d r) (Output.nodup B d r)).mpr
  rintro ⟨s,t⟩
  exact (memKey cold done).trans (Output.mem B d r s t).symm

theorem observedAtRow (cold : v.state 0 = Pair.initial B)
    {d : D} {r : R} {k : Nat} {e : Item} :
    Inverse.atRow (fun c => observe v c d r n) B d r k = some e ↔
      Actual v d r n e ∧ e.row B d r = k :=
  Inverse.atRow_iff cold (fun _ => rfl)

theorem observedPull (cold : v.state 0 = Pair.initial B)
    {d : D} {r : R} {s : S} {t : Nat} {e : Item} :
    Inverse.pull (fun c => observe v c d r n) B d r s t = some e ↔
      Actual v d r n e ∧ e.key B = (s,t) :=
  Inverse.pull_iff cold (fun _ => rfl)

theorem observedAtRow_iff (cold : v.state 0 = Pair.initial B) {d : D} {r : R}
    {i : Nat} {e : Item} :
    Inverse.atRow (fun c => observe v c d r n) B d r i = some e ↔
      e ∈ observedItems v d r n ∧ e.row B d r = i := by
  rw [Inverse.atRow_iff (x:=fun c => observe v c d r n) cold (fun _ => rfl),memObservedItems cold]

theorem rowUnique (cold : v.state 0 = Pair.initial B) {d : D} {r : R} {e f : Item}
    (left : e ∈ observedItems v d r n) (right : f ∈ observedItems v d r n)
    (same : e.row B d r = f.row B d r) : e = f :=
  ((memObservedItems cold).mp left).byRow ((memObservedItems cold).mp right) same

#assert_proof_axioms itemsNodup
#assert_proof_axioms observedCountOne
#assert_proof_axioms observedCountZero
#assert_proof_axioms keyCountOne
#assert_proof_axioms keyCountZero
#assert_proof_axioms keysPerm
#assert_proof_axioms observedAtRow_iff
#assert_proof_axioms rowUnique
end Q1.OccurrenceDelivery.Ledger
