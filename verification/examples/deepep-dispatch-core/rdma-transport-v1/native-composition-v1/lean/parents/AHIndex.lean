import AHClock

/-! Reverse indexing on the same global trace. Empty idle tags do
not identify a particular attempted instruction, so the inverse
is stated only for actual observations and effects. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


variable {j l : Nat} {tagged : Tag}

def LabelAt (s : S) (fs : List Global) (k : Nat) (b : Tag) :=
  ∃ f, fs[k]? = some f ∧ b ∈ tags s f.action

theorem LabelAt.member (h : LabelAt s fs k b) : b ∈ labels s fs := by
  obtain ⟨f,eq,yes⟩ := h
  exact List.mem_flatMap.mpr ⟨f,List.mem_of_getElem? eq,yes⟩

theorem LabelAt.before (h : LabelAt s fs k b) : k < fs.length := by
  obtain ⟨f,eq,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp eq).choose

theorem LabelAt.split (h : LabelAt s (xs ++ ys) k b) :
    LabelAt s xs k b ∨ xs.length ≤ k ∧ LabelAt s ys (k-xs.length) b := by
  unfold LabelAt at *
  by_cases lt : k < xs.length
  · left
    simp only [List.getElem?_append_left lt] at h
    exact h
  · have le := Nat.le_of_not_gt lt
    simp only [List.getElem?_append_right le] at h
    exact .inr ⟨le,h⟩

theorem columnLabel {j : Fin (col s fs).length}
    (member : b ∈ tag ((col s fs).get j).action) : LabelAt s fs j.val b := by
  have lt : j.val < fs.length := by simpa using j.isLt
  refine ⟨fs[j.val],List.getElem?_eq_getElem lt,?_⟩
  rw [List.get_eq_getElem] at member
  change b ∈ tag ((fs.map (projectOne s))[j.val]).action at member
  rw [List.getElem_map] at member
  change b ∈ tag (joint fs[j.val].action s) at member
  cases op : fs[j.val].action with
  | senders => rw [op] at member; exact member
  | receive => rw [op] at member; contradiction

theorem Coupled.reflect (h : Coupled u c d n t fs) (site : LabelAt s fs k b) :
    ∃ i, i < n ∧ During u c d i fs k ∧ b ∈ expected u d s i := by
  induction h with
  | initial => have := site.before; contradiction
  | @more j p f q zs old edges here tagged ih =>
    rcases site.split with past | ⟨start,current⟩
    · obtain ⟨l,lt,inside,actual⟩ := ih past
      exact ⟨l,by omega,inside.append zs,actual⟩
    have bound := site.before
    rw [List.length_append] at bound
    exact ⟨j,Nat.lt_succ_self j,⟨p,f,q,zs,[],old,edges,here,tagged,
      (List.append_nil _).symm,start,bound⟩,(tagged s) ▸ current.member⟩

theorem Occurs.reflect (occ : Occurs u c d n s fs v xs o t) (site : LabelAt s xs k b) :
    ∃ i, i < n ∧ During u c d i xs k ∧ b ∈ expected u d s i := by
  obtain ⟨⟨p,f,extra,h,_,quiet,eq⟩,_⟩ := occ
  subst xs
  rcases site.split with old | ⟨_,bad⟩
  · obtain ⟨i,lt,span,mem⟩ := h.reflect old
    exact ⟨i,lt,span.append extra,mem⟩
  have wrong := bad.member
  rw [quiet] at wrong
  contradiction

def rank (s : S) (fs : List Global) (i : Nat) := (labels s (fs.take i)).length

theorem rankMono (le : k ≤ l) (s : S) (fs : List Global) : rank s fs k ≤ rank s fs l := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    simp [rank,labels,List.take_add_one]

theorem LabelAt.strict (site : LabelAt s fs k b) : rank s fs k < rank s fs (k+1) := by
  obtain ⟨f,eq,yes⟩ := site
  have pos := List.length_pos_of_mem yes
  simp [rank,labels,List.take_add_one,eq,pos]

theorem rankCut (h : Coupled u c d i t xs) (tail : List Global) (s : S) :
    rank s (xs ++ tail) xs.length = ((List.range i).flatMap (expected u d s)).length := by
  rw [rank,List.take_left,h.actions]

theorem counts (le : i ≤ j) (u : Run a) (d : D) (s : S) :
    ((List.range i).flatMap (expected u d s)).length ≤
      ((List.range j).flatMap (expected u d s)).length := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    simp [List.range_succ,List.flatMap_append]

theorem During.order (early : During u c d i fs k) (late : During u c d j fs l)
    (nonempty : LabelAt s fs k b) (le : k ≤ l) : i ≤ j := by
  apply Nat.le_of_not_gt
  intro rev
  obtain ⟨p,f,q,xs,r,h,_,_,_,eq,lo,_⟩ := early
  obtain ⟨p',f',q',xs',r',h',steps,here,tagged,eq',_,hi⟩ := late
  have a := rankCut h (xs ++ r) s
  rw [←List.append_assoc,←eq] at a
  have b := rankCut (Coupled.more h' steps here tagged) r' s
  rw [←eq'] at b
  have left := rankMono lo s fs
  have strict := nonempty.strict
  have right := rankMono (show k+1 ≤ (f' ++ xs').length by rw [List.length_append]; omega) s fs
  have previous := counts (i := j+1) rev u d s
  omega

#assert_proof_axioms Occurs.reflect
#assert_proof_axioms During.order
end Q1.Progress.CreditBridge.Lift
