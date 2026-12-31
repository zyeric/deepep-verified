import AHOnly
import AHOccurrence

/-! A unique visible effect can be surrounded only by idle steps on
this column. The two endpoints therefore differ from that edge's
endpoints only in their logical clock. -/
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


theorem sole (path : Prefix (link a c d) (a.policy d) v fs)
    (steps : Segment a c d v t xs) (eq : labels s xs = [b]) :
    ∃ k act y n, Step (spec a c d s) {(v.input s) with now := k} (joint act s) y ∧
      tags s act = [b] ∧ t.input s = {y with now := n} := by
  induction steps with
  | initial => contradiction
  | @append p q old act prior edge ih =>
    have cut : labels s old ++ tags s act = [b] := by
      rwa [labels,List.flatMap_append,List.flatMap_singleton] at eq
    have last := (ForwardCredit.Joint.split (InFlight.Product.project (concat path prior) s).1
      (ForwardCredit.Pipeline.forward edge)).2 s
    cases prev : labels s old with
    | nil =>
      obtain ⟨j,keep⟩ := noAction path prior prev
      rw [keep] at last
      rw [prev,List.nil_append] at cut
      exact ⟨j,act,_,_,last,cut,rfl⟩
    | cons z zs =>
      rw [prev,List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at cut
      obtain ⟨j,a,y,n,step,label,same⟩ := ih (by rw [prev,cut.1,cut.2.1])
      have clock : q.input s = {(p.input s) with now := (p.input s).now+1} := by
        rw [quiet cut.2.2] at last
        generalize p.input s = x, q.input s = w at last ⊢
        cases last; rfl
      exact ⟨j,a,y,_,step,label,by rw [clock,same]⟩

theorem Coupled.unit (h : Coupled u c d n t fs) (lt : i < n) (one : expected u d s i = [b]) :
    ∃ x act y, Fields d s (u.state i) x ∧ Only u d s i x ∧
      Step (spec a c d s) x (joint act s) y ∧ tags s act = [b] ∧
      Fields d s (u.state (i+1)) y := by
  obtain ⟨p,f,q,z,_,old,steps,labs,here,_⟩ := h.attempt lt
  obtain ⟨k,act,y,m,edge,label,final⟩ := sole old.path steps ((labs s).trans one)
  have aft := here.sources s
  rw [final] at aft
  exact ⟨_,act,y,(old.snapshot.sources s).tick k,⟨(old.only s).reports,(old.only s).payments⟩,
    edge,label,⟨aft.lane,aft.bits,aft.sent,aft.published,aft.applied,aft.cache,aft.scanner,aft.queue⟩⟩

theorem asObserve (mem : tags s o = [.observe w k]) :
    ∃ p : Payment, joint o s = .observe w p ∧ p.amount = k := by
  cases o with
  | receive => simp [tags] at mem
  | senders f =>
    simp only [tags] at mem
    simp only [joint]
    cases kind : f s <;> rw [kind] at mem
    case coord p => cases p <;> simp [tag] at mem
    case observe w' p =>
      simp [tag] at mem
      rw [mem.1]; exact ⟨p,rfl,mem.2⟩
    all_goals simp [tag] at mem

theorem asHead (mem : tags s o = [.head r k]) : joint o s = .coord (.head r k) := by
  cases o with
  | receive => simp [tags] at mem
  | senders f =>
    simp only [tags] at mem
    simp only [joint]
    cases kind : f s <;> rw [kind] at mem
    case coord p =>
      cases p <;> simp [tag] at mem
      rw [mem.1,mem.2]
    all_goals simp [tag] at mem

theorem asClose (mem : tags s o = [.close]) : joint o s = .coord .close := by
  cases o with
  | receive => simp [tags] at mem
  | senders f =>
    simp only [tags] at mem
    simp only [joint]
    cases kind : f s <;> rw [kind] at mem
    case coord p => cases p <;> first | rfl | simp [tag] at mem
    all_goals simp [tag] at mem

theorem mustStop (step : Step g x (.coord .close) y) (empty : x.book.cell.sample = none) :
    y.book.cell.stopped = true := by
  cases step with
  | coord edge =>
    simp only [ForwardCredit.Scan,ForwardCredit.Poll.action,History.tick] at edge
    split at edge
    · obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp edge
      simp only [Credit.coordinate,empty] at e
      repeat first | split at e | contradiction
      all_goals cases e <;> rfl
    · contradiction

#assert_proof_axioms Coupled.unit
#assert_proof_axioms mustStop
end Q1.Progress.CreditBridge.Lift
