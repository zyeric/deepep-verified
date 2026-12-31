import CreditProjection

/-! Transport absolute F2 frame indices back to their containing B
attempts. A cut is a boundary between lists, not a clock equality.
The same construction applies to any increasing projection. -/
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
abbrev col := InFlight.Product.column (n := 8)

def During (u : Run a) (c d : D) (i : Nat) (fs : List Global) (tick : Nat) :=
  ∃ p f q xs rest, Coupled u c d i p f ∧ Segment a c d p q xs ∧
    Snapshot d (u.state (i+1)) q ∧ (∀ s, labels s xs = expected u d s i) ∧
    fs = f ++ xs ++ rest ∧ f.length ≤ tick ∧ tick < f.length + xs.length

theorem During.append (h : During u c d i fs k) (extra : List Global) :
    During u c d i (fs ++ extra) k := by
  obtain ⟨p,f,q,xs,rest,old,steps,matched,labels,eq,lo,hi⟩ := h
  exact ⟨p,f,q,xs,rest ++ extra,old,steps,matched,labels,by rw [eq,List.append_assoc _ rest],lo,hi⟩

abbrev Increasing (g : Spec 8) (value : F → Nat) :=
  ∀ {x y : F} {a}, ForwardCredit.Reached g x → Step g x a y → value x ≤ value y

def Pass (value : F → Nat) (k : Nat) (f : Frame) :=
  value f.before < k ∧ k ≤ value f.after

variable {vf : F → Nat} {cf : List Frame}

theorem fromSegment (path : InFlight.Segment g x y cf) (lo : vf x < k) (hi : k ≤ vf y) :
    ∃ j : Fin cf.length, Pass vf k (cf.get j) := by
  induction path with
  | initial => omega
  | @append a b fs act prior edge ih =>
    by_cases paid : k ≤ vf a
    · obtain ⟨j,hit⟩ := ih paid
      refine ⟨⟨j.val,by simp; omega⟩,?_⟩
      simpa [List.get_eq_getElem,List.getElem_append_left j.isLt] using hit
    · refine ⟨⟨fs.length,by simp⟩,?_⟩
      simp [Pass,List.get_eq_getElem,Nat.lt_of_not_ge paid,hi]

theorem exclusivePass (path : ForwardCredit.Run g x cf) (inc : Increasing g vf)
    {j l : Fin cf.length} (left : Pass vf k (cf.get j)) (right : Pass vf k (cf.get l)) : j = l := by
  rcases Nat.lt_trichotomy j.val l.val with lt | eq | gt
  · exact False.elim (Nat.not_lt_of_ge
      (Nat.le_trans left.2 (ForwardCredit.between path vf inc lt)) right.1)
  · exact Fin.ext eq
  exact False.elim (Nat.not_lt_of_ge
    (Nat.le_trans right.2 (ForwardCredit.between path vf inc gt)) left.1)

theorem insidePass (path : ForwardCredit.Run g x cf) (inc : Increasing g vf)
    {f xs tail : List Frame} (cat : cf = f ++ xs ++ tail)
    {j : Fin cf.length} (hit : Pass vf k (cf.get j))
    (inside : ∃ l : Fin xs.length, Pass vf k (xs.get l)) :
    f.length ≤ j.val ∧ j.val < f.length + xs.length := by
  obtain ⟨l,here⟩ := inside
  subst cf
  let z : Fin (f ++ xs ++ tail).length := ⟨f.length + l.val,by simp; omega⟩
  have eq : (f ++ xs ++ tail).get z = xs.get l := by
    have bound : f.length + l.val < (f ++ xs).length := by simp
    simp only [z,List.get_eq_getElem,List.getElem_append_left bound]
    simp
  have same := exclusivePass path inc (j := j) (l := z) hit (eq.symm ▸ here)
  rw [same]; unfold z; simp

@[simp] theorem colLength (s : S) (xs : List Global) : (col s xs).length = xs.length :=
  List.length_map _

theorem firstPass (h : Coupled u c d n t fs) (lt : i < n) (s : S)
    {full : List Global} (path : Prefix (link a c d) (a.policy d) v (fs ++ full))
    (inc : Increasing (spec a c d s) vf)
    (measure : World → Nat)
    (amount : ∀ y z, Fields d s y z → vf z = (measure y : Nat))
    (lo : measure (u.state i) < k) (hi : k ≤ measure (u.state (i+1)))
    {j : Fin (col s (fs ++ full)).length} (hit : Pass vf k ((col s (fs ++ full)).get j)) :
    During u c d i fs j.val := by
  obtain ⟨p,f,q,xs,rest,old,steps,tags,here,_,eq⟩ := h.attempt lt
  have part := (InFlight.Product.split (InFlight.Product.project old.path s).1 steps s).2
  have cross := fromSegment (vf := vf) (k := k) part
    (by rw [amount _ _ (old.snapshot.sources s)]; exact lo)
    (by rw [amount _ _ (here.sources s)]; exact hi)
  have cat : col s (fs ++ full) = col s f ++ col s xs ++ col s (rest ++ full) := by
    simp only [col,InFlight.Product.column,eq,List.map_append,List.append_assoc]
  have bounds := insidePass (InFlight.Product.project path s).2 inc cat hit cross
  simp only [colLength] at bounds
  exact ⟨p,f,q,xs,rest,old,steps,here,tags,eq,bounds⟩

#assert_proof_axioms firstPass
end Q1.Progress.CreditBridge.Lift
