import AHStutter
import AHAgreement

/-! A change to B's progress cut has an observable F2 action at that
clock, except for the local join of a token with no destinations. No
remote storage or credit is charged for that local operation. -/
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


structure LocalJoin (u : Run a) (i : Nat) : Prop where
  silent : Silent u i
  token : ∃ s t, Pack u s t i ∧ u.site i = .start s t ∧
    (∀ d, t ∉ a.tokens d s) ∧ (u.cut i).joined s = false ∧ (u.cut (i+1)).joined s = true

theorem Silent.cut (h : Silent u i)
    (all : ∀ s, (u.cut (i+1)).joined s = (u.cut i).joined s) :
    u.cut (i+1) = u.cut i := by
  have links := funext fun d => funext (h.link d)
  have ports := funext fun d => funext (h.ports d)
  have stopped : (u.cut (i+1)).exited = (u.cut i).exited := funext fun d => (h.scan d).2
  have jobs := funext all
  generalize u.cut i = x, u.cut (i+1) = y at jobs links ports stopped ⊢
  cases x; cases y; dsimp only at *
  rw [jobs,links,ports,stopped]

theorem Silent.joined (h : Silent u i) (strict : u.cut (i+1) ≠ u.cut i) : LocalJoin u i := by
  have existsJob : ∃ s, (u.cut i).joined s = false ∧ (u.cut (i+1)).joined s = true := by
    apply Classical.byContradiction
    intro no
    apply strict
    apply h.cut
    intro s
    cases old : (u.cut i).joined s with
    | true => exact (u.mono i).joined s old
    | false =>
      cases new : (u.cut (i+1)).joined s with
      | false => rfl
      | true => exact False.elim (no ⟨s,old,new⟩)
  obtain ⟨s,off,on⟩ := existsJob
  have ready (t) (mem : t ∈ List.range (a.count s)) :
      ((u.state (i+1)).tx s).done a s t := of_decide_eq_true on t mem
  have uncovered : ∃ t ∈ List.range (a.count s), ((u.state i).tx s).packed t = false := by
    apply Classical.byContradiction
    intro no
    apply Bool.false_ne_true
    apply off.symm.trans
    apply decide_eq_true
    intro t mem
    refine ⟨?_,fun d hit => h.board d s _ ((ready t mem).2 d hit)⟩
    cases eq : ((u.state i).tx s).packed t with
    | false => exact False.elim (no ⟨t,mem,eq⟩)
    | true => rfl
  obtain ⟨t,mem,miss⟩ := uncovered
  have pack : Pack u s t i := ⟨miss,(ready t mem).1⟩
  refine ⟨h,s,t,pack,(packSite u s pack).1,?_,off,on⟩
  intro d hit
  have early := h.board d s _ ((ready t mem).2 d hit)
  obtain ⟨j,token,marked,eq⟩ := (((u.sound i).tx s).lane d).marked _ early
  obtain rfl := Drop.sameToken token hit eq
  exact Bool.false_ne_true (miss.symm.trans marked)

def Visible (u : Run a) (i : Nat) := ∃ d s b, b ∈ expected u d s i

theorem activity (strict : u.cut (i+1) ≠ u.cut i) : Visible u i ∨ LocalJoin u i := by
  by_cases silent : Silent u i
  · exact .inr (silent.joined strict)
  left
  apply Classical.byContradiction
  intro no
  apply silent
  intro d s
  cases eq : expected u d s i with
  | nil => rfl
  | cons b xs => exact False.elim (no ⟨d,s,b,by rw [eq]; exact List.mem_cons_self⟩)

def Recorded (u : Run a) (c d : D) (i : Nat) (fs : List Global) :=
  ∃ s b p f q xs rest, b ∈ expected u d s i ∧ Coupled u c d i p f ∧
    Segment a c d p q xs ∧ (∀ j, labels j xs = expected u d j i) ∧ fs = f ++ xs ++ rest ∧
    ∃ j : Fin xs.length, b ∈ tags s (xs.get j).action ∧
      Act (link a c d) (a.policy d) (xs.get j).before (xs.get j).action (xs.get j).after

theorem Coupled.record (h : Coupled u c d n t fs) (lt : i < n)
    (mem : b ∈ expected u d s i) : Recorded u c d i fs := by
  obtain ⟨p,f,q,xs,rest,old,steps,eq,_,_,cat⟩ := h.attempt lt
  have visible : b ∈ labels s xs := (eq s).symm ▸ mem
  obtain ⟨frame,inside,effect⟩ := List.mem_flatMap.mp visible
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp inside
  exact ⟨s,b,p,f,q,xs,rest,mem,old,steps,eq,cat,j,effect,steps.edge_at j⟩

theorem effective (strict : u.cut (i+1) ≠ u.cut i) (lt : i < n)
    (all : ∀ d, ∃ t fs, Coupled u c d n t fs) :
    LocalJoin u i ∨ ∃ d, (∃ t fs, Coupled u c d n t fs) ∧
      ∀ t fs, Coupled u c d n t fs → Recorded u c d i fs := by
  rcases activity strict with ⟨d,s,b,hit⟩ | join
  · exact .inr ⟨d,all d,fun _ _ h => h.record lt hit⟩
  · exact .inl join

#assert_proof_axioms activity
#assert_proof_axioms effective
end Q1.Progress.CreditBridge.Lift
