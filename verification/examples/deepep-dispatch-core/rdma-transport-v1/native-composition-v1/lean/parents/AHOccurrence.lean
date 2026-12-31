import AHExact

/-! A singleton tag of one native attempt points to an actual global
edge inside that attempt, with the exact earlier history attached.
Silent steps on its column preserve the entire state except the clock. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j : Nat} {w : W} {r : R} {b : Tag} {e : N9.ForwarderBatch.Event}

theorem quiet (silent : tags s o = []) : joint o s = .idle := by
  cases o with
  | receive => contradiction
  | senders f =>
    simp only [tags] at silent
    simp only [joint]
    cases op : f s <;> rw [op] at silent
    case coord p => cases p <;> contradiction
    all_goals first | contradiction | rfl

theorem asLand (event : .land w j ∈ tags s o) : joint o s = .land w j := by
  cases o with
  | receive => simp [tags] at event
  | senders f =>
    simp only [tags] at event
    simp only [joint]
    cases op : f s <;> rw [op] at event
    case coord p => cases p <;> simp [tag] at event
    all_goals simp [tag] at event
    rw [event.1,event.2]

theorem asRow (event : .row r e ∈ tags s o) :
    ForwardCredit.Pipeline.localOp r o = .upstream (.reader r e) ∨ s ≠ 0 := by
  by_cases same : s = 0
  · left; subst s
    cases o with
    | receive => simp [tags] at event
    | senders f =>
      simp only [tags] at event
      simp only [ForwardCredit.Pipeline.localOp]
      cases op : f 0 <;> rw [op] at event
      case coord p => cases p <;> simp [tag] at event
      all_goals simp [tag] at event
      rw [event.1,event.2]
  exact .inr same

theorem noAction (path : Prefix (link a c d) (a.policy d) v fs)
    (steps : Segment a c d v t xs) (silent : labels s xs = []) :
    ∃ n, t.input s = {(v.input s) with now := n} := by
  induction steps with
  | initial => exact ⟨_,rfl⟩
  | @append p q old op prior edge ih =>
    rw [labels,List.flatMap_append,List.flatMap_singleton,List.append_eq_nil_iff] at silent
    obtain ⟨n,eq⟩ := ih silent.1
    have one := (ForwardCredit.Joint.split (InFlight.Product.project (concat path prior) s).1
      (ForwardCredit.Pipeline.forward edge)).2 s
    rw [quiet silent.2] at one
    have next : q.input s = {(p.input s) with now := (p.input s).now+1} := by
      generalize p.input s = z, q.input s = y at one ⊢
      cases one; rfl
    exact ⟨_,by rw [next,eq]⟩

theorem pick (steps : Segment a c d v t xs) (only : labels s xs = [b]) :
    ∃ l p act q r, Segment a c d v p l ∧ labels s l = [] ∧
      Act (link a c d) (a.policy d) p act q ∧ b ∈ tags s act ∧
      xs = l ++ [⟨p,act,q⟩] ++ r := by
  induction steps with
  | initial => contradiction
  | @append p q old op prior edge ih =>
    have tagEq : labels s old ++ tags s op = [b] := by
      rwa [labels,List.flatMap_append,List.flatMap_singleton] at only
    cases left : labels s old with
    | nil =>
      rw [left,List.nil_append] at tagEq
      exact ⟨old,p,op,q,[],prior,left,edge,by simp [tagEq],(List.append_nil _).symm⟩
    | cons t ts =>
      rw [left,List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at tagEq
      obtain ⟨l,w,y,z,r,first,none,step,mem,eq⟩ := ih (by rw [left,tagEq.1,tagEq.2.1])
      exact ⟨l,w,y,z,r ++ [⟨p,op,q⟩],first,none,step,mem,by rw [eq,List.append_assoc _ r]⟩

def Occurs (u : Run a) (c d : D) (i : Nat) (s : S) (fs : List Global)
    (p : P) (f : List Global) (op : Move) (q : P) :=
  (∃ v g l, Coupled u c d i v g ∧ Segment a c d v p l ∧ labels s l = [] ∧ f = g ++ l) ∧
  Prefix (link a c d) (a.policy d) p f ∧ Act (link a c d) (a.policy d) p op q ∧
    ∃ rest, fs = f ++ [⟨p,op,q⟩] ++ rest

theorem Coupled.locate (h : Coupled u c d n t fs) (lt : i < n)
    (one : expected u d s i = [b]) :
    ∃ p f op q, Occurs u c d i s fs p f op q ∧ Fields d s (u.state i) (p.input s) ∧
      b ∈ tags s op := by
  obtain ⟨w,g,z,xs,r,old,steps,labelsAt,_,_,eq⟩ := h.attempt lt
  obtain ⟨l,p,op,q,tail,first,none,edge,mem,formula⟩ := pick steps ((labelsAt s).trans one)
  obtain ⟨k,same⟩ := noAction old.path first none
  refine ⟨p,g ++ l,op,q,⟨⟨w,g,l,old,first,none,rfl⟩,concat old.path first,edge,tail ++ r,?_⟩,?_,mem⟩
  · rw [eq,formula]; simp only [List.append_assoc]
  rw [same]; exact (old.snapshot.sources s).tick k

theorem expectLand (mark : Mark u d s i j) {token : Nat}
    (site : u.site i = .mark s token d) (ticket : a.ticket d s token = j) :
    expected u d s i = [.land (Input.warp token) j] := by
  have wire : (u.state (i+1)).wire d s = (u.state i).wire d s := by
    rw [u.next]
    simp [World.advance,site,Site.wire,Wire.attempt,Wire.credit]
  simp only [expected,controls,txTags,site,pollTags,markTags,ticket,mark.1,mark.2,wire,
    wireTags,ownerTags]
  simp

#assert_proof_axioms Coupled.locate
#assert_proof_axioms expectLand
end Q1.Progress.CreditBridge.Lift
