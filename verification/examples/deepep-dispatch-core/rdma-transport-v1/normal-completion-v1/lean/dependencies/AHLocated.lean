import CreditTimeline

/-! Take a *specific* reader operation from a B prefix and locate it
in the chosen global prefix preceding this overwrite. Every column
sees that same row action. The pre-state at this very index carries
the original reader and ring bitmap. -/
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
variable {e : Event} {mark : Nat}

theorem jointRow (h : .row r e ∈ tags s o) : joint o s = .reader r e := by
  cases o with
  | receive => contradiction
  | senders p =>
    simp only [tags] at h
    simp only [joint]
    cases eq : p s <;> rw [eq] at h
    case coord a => cases a <;> contradiction
    case reader =>
      obtain ⟨rfl,rfl⟩ := Tag.row.inj (List.mem_singleton.mp h)
      rfl
    all_goals contradiction

structure ReaderAt (u : Run a) (c d : D) (s : S) (r : R) (xs : List Global)
    (i : Nat) (j : Fin (col s xs).length) (e : Event) : Prop where
  emitted : u.event d r i = some e
  action : ((col s xs).get j).action = .reader r e
  span : During u c d i xs j.val
  aligned : Fields d s (u.state i) ((col s xs).get j).before

variable {j₁ j₂ : Fin (col s xs).length}

theorem ReaderAt.visible (hit : ReaderAt u c d s r xs i j₁ e) :
    LabelAt s xs j₁.val (.row r e) :=
  columnLabel (j := j₁) (by rw [hit.action]; simp [tag])

theorem Occurs.readerAt (occ : Occurs u c d mark s fs v xs o t)
    (lt : i < mark) (event : u.event d r i = some e) :
    ∃ j, ReaderAt u c d s r xs i j e := by
  obtain ⟨⟨p,f,zs,h,_,_,eq⟩,_⟩ := occ
  obtain ⟨x,z,y,ys,tail,old,steps,matched,snap,_,eq'⟩ := h.attempt lt
  obtain ⟨l,q,act,q',ls,before,silent,_,yes,formula⟩ :=
    pick steps ((matched s).trans (expectRow event s))
  obtain ⟨tick,localEq⟩ := noAction old.path before silent
  have cat : xs = z ++ ys ++ (tail ++ zs) := by rw [eq,eq',List.append_assoc _ tail]
  have hi : z.length + l.length < z.length + ys.length := by simp [formula]
  have len : z.length + l.length < (col s xs).length := by rw [colLength,cat]; simp; omega
  let j : Fin (col s xs).length := ⟨z.length+l.length,len⟩
  have shape : xs = (z ++ l) ++ (⟨q,act,q'⟩ :: (ls ++ (tail ++ zs))) := by
    simp [cat,formula,List.append_assoc]
  have idx := List.getElem?_eq_some_iff.mp (show xs[z.length+l.length]? = some ⟨q,act,q'⟩ by
    rw [shape,←List.length_append]; simp)
  have rep : (col s xs).get j = projectOne s ⟨q,act,q'⟩ := by
    simp only [j,List.get_eq_getElem,col,InFlight.Product.column,List.getElem_map]
    rw [idx.choose_spec]
  refine ⟨j,event,?_,⟨x,z,y,ys,tail ++ zs,old,steps,snap,matched,cat,by simp [j],hi⟩,?_⟩
  · rw [rep]; exact jointRow yes
  rw [rep]
  change Fields _ _ _ (q.input s)
  rw [localEq]
  exact (old.snapshot.sources s).tick tick

theorem Fields.current (h : Fields d s (u.state i) z) (live : present (u.state i) d s q) (c : D) :
    ForwardCredit.Current (spec a c d s) z q :=
  ⟨(h.bits q).mpr live.1,fun l lt eq =>
    Bool.eq_false_iff.mpr fun bad => live.2 l lt eq ((h.bits l).mp bad)⟩

structure UseAt (u : Run a) (c d : D) (s : S) (r : R) (xs : List Global)
    (q i : Nat) (j : Fin (col s xs).length) (e : Event) : Prop where
  row : ReaderAt u c d s r xs i j e
  original : Access u d s r q i e
  ordinal : (((col s xs).get j).before.atRow (spec a c d s) r).safe = q
  live : ForwardCredit.Current (spec a c d s) ((col s xs).get j).before q

theorem Occurs.useAt (occ : Occurs u c d mark s fs v xs o t)
    (lt : i < mark) (access : Access u d s r q i e) :
    ∃ j, UseAt u c d s r xs q i j e := by
  obtain ⟨j,actual⟩ := occ.readerAt lt access.1
  refine ⟨j,actual,access,?_,actual.aligned.current access.2.2 c⟩
  rw [ForwardCredit.State.atRow,actual.aligned.lane]
  exact access.2.1

#assert_proof_axioms jointRow
#assert_proof_axioms Occurs.readerAt
#assert_proof_axioms Occurs.useAt
end Q1.Progress.CreditBridge.Lift
