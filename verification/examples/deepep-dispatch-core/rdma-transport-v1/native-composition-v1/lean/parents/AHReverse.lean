import AHTells

/-! The nested prefixes used by a bill, its votes and its stores all use
the same absolute frame positions. Reflect an arbitrary reader frame,
and project a specific native close in the other direction. -/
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


open N9.ForwarderBatch (Event)
variable {cf : List Frame} {e : Event} {l : Nat}

theorem earlier {j : Fin cf.length} (part : cf <+: col s xs)
    (mem : b ∈ tag (cf.get j).action) : LabelAt s xs j.val b := by
  obtain ⟨tail,cat⟩ := part
  have lt : j.val < (col s xs).length := by rw [←cat,List.length_append]; omega
  apply columnLabel (j := ⟨j.val,lt⟩)
  simp only [List.get_eq_getElem] at mem ⊢
  simpa only [←cat,List.getElem_append_left j.isLt] using mem

theorem Occurs.rowTime (occ : Occurs u c d n s fs v xs o t)
    {j : Fin cf.length} (part : cf <+: col s xs)
    (act : (cf.get j).action = .reader r e) :
    ∃ i, i < n ∧ During u c d i xs j.val ∧ u.event d r i = some e := by
  have index := earlier (j := j) (b := .row r e) part (by rw [act]; simp [tag])
  obtain ⟨i,lt,whenRead,mem⟩ := occ.reflect index
  exact ⟨i,lt,whenRead,tells mem⟩

theorem During.strict (early : During u c d i xs k) (late : During u c d j xs l)
    (visible : LabelAt s xs l b) (lt : i < j) : k < l :=
  Nat.lt_of_not_ge fun rev => Nat.not_lt_of_ge (late.order early visible rev) lt

theorem Occurs.closeAt (occ : Occurs u c d n s fs v xs o t)
    (lo : i < n) (here : expected u d s i = [.close]) :
    ∃ j : Fin (col s xs).length, During u c d i xs j.val ∧
      ((col s xs).get j).action = .coord .close := by
  obtain ⟨⟨p,f,zs,h,_,_,eq⟩,_⟩ := occ
  obtain ⟨x,z,y,ys,tail,old,steps,matched,snap,_,eq'⟩ := h.attempt lo
  obtain ⟨l,q,act,q',ls,before,_,_,yes,formula⟩ := pick steps ((matched s).trans here)
  have vis : tags s act = [.close] := by
    cases act with
    | receive => contradiction
    | senders f =>
      simp only [tags] at yes ⊢
      cases eg : f s <;> rw [eg] at yes
      case coord p => cases p <;> first | rfl | contradiction
      all_goals contradiction
  have cat : xs = z ++ ys ++ (tail ++ zs) := by rw [eq,eq',List.append_assoc _ tail]
  have hi : z.length + l.length < z.length + ys.length := by simp [formula]
  have len : z.length + l.length < (col s xs).length := by rw [colLength,cat]; simp; omega
  refine ⟨⟨z.length+l.length,len⟩,⟨x,z,y,ys,tail ++ zs,old,steps,snap,matched,cat,by simp,hi⟩,?_⟩
  have shape : xs = (z ++ l) ++ (⟨q,act,q'⟩ :: (ls ++ (tail ++ zs))) := by
    simp [cat,formula,List.append_assoc]
  simp only [List.get_eq_getElem,col,InFlight.Product.column,List.getElem_map]
  have frame : xs[z.length+l.length]'(by simpa using len) = ⟨q,act,q'⟩ := by
    have idx := List.getElem?_eq_some_iff.mp (show xs[z.length+l.length]? = some ⟨q,act,q'⟩ by
      rw [shape,←List.length_append]; simp)
    exact idx.choose_spec
  rw [frame]
  exact asClose vis

#assert_proof_axioms Occurs.rowTime
#assert_proof_axioms Occurs.closeAt
end Q1.Progress.CreditBridge.Lift
