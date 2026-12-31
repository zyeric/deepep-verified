import AHOwners

/-! Every B attempt fixes the two exact action lists, in order.
Histories grow by concatenation. The cut theorem recovers any actual
segment of this same final history, including zero-length segments. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n : Nat}

inductive Coupled (u : Run a) (c d : D) : Nat → P → List Global → Prop
  | initial (init : u.state 0 = World.initial a) : Coupled u c d 0 (cold a c d) []
  | more {i p f t xs} (old : Coupled u c d i p f) (path : Segment a c d p t xs)
      (matchAt : Snapshot d (u.state (i+1)) t)
      (exactActions : ∀ s, labels s xs = expected u d s i) :
      Coupled u c d (i+1) t (f ++ xs)

theorem Coupled.init (h : Coupled u c d n t fs) : u.state 0 = World.initial a := by
  induction h with
  | initial e => exact e
  | more _ _ _ _ ih => exact ih

theorem Coupled.path (h : Coupled u c d n t fs) :
    Prefix (link a c d) (a.policy d) t fs := by
  induction h with
  | initial => exact .initial
  | more _ edge _ _ ih => exact concat ih edge

theorem Coupled.snapshot (h : Coupled u c d n t fs) : Snapshot d (u.state n) t := by
  cases h with
  | initial start => rw [start]; exact coldSnapshot a c d
  | more _ _ here _ => exact here

theorem Coupled.past (h : Coupled u c d n t fs) (s : S) : Past u d s n (t.input s) := by
  induction h with
  | initial start => exact Past.start start c d s
  | more old edge here tagged ih =>
    exact ih.next (keepSide old.path edge s) (here.sources s)
      (InFlight.Product.project (concat old.path edge) s).2.reachable

theorem Coupled.actions (h : Coupled u c d n t fs) (s : S) :
    labels s fs = (List.range n).flatMap (expected u d s) := by
  induction h with
  | initial => rfl
  | @more i p f q xs old edge here tagged ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←ih,←tagged s]
    exact List.flatMap_append

theorem Coupled.cut (h : Coupled u c d n t fs) (le : i ≤ n) :
    ∃ p f rest, Coupled u c d i p f ∧ Segment a c d p t rest ∧ fs = f ++ rest := by
  induction h with
  | initial start =>
    obtain rfl : i = 0 := by omega
    exact ⟨_,_,[],.initial start,.initial,rfl⟩
  | @more j p f q xs old edge here tagged ih =>
    by_cases eq : i = j+1
    · subst i; exact ⟨_,_,[],.more old edge here tagged,.initial,(List.append_nil _).symm⟩
    obtain ⟨w,b,r,prior,steps,eq⟩ := ih (by omega)
    exact ⟨w,b,r ++ xs,prior,concat steps edge,by rw [eq,List.append_assoc]⟩

theorem Coupled.attempt (h : Coupled u c d n t fs) (lt : i < n) :
    ∃ p f q xs rest, Coupled u c d i p f ∧ Segment a c d p q xs ∧
      (∀ s, labels s xs = expected u d s i) ∧ Snapshot d (u.state (i+1)) q ∧
      Segment a c d q t rest ∧ fs = f ++ xs ++ rest := by
  obtain ⟨q,b,r,prior,steps,eq⟩ := h.cut (i := i+1) lt
  cases prior with
  | more old edge here tagged => exact ⟨_,_,_,_,r,old,edge,tagged,here,steps,eq⟩

theorem Coupled.step (h : Coupled u c d i v fs) (ok : ReadAt u d i) :
    ∃ t xs, Segment a c d v t xs ∧ Snapshot d (u.state (i+1)) t ∧
      (∀ s, labels s xs = expected u d s i) ∧ Coupled u c d (i+1) t (fs ++ xs) := by
  obtain ⟨q,f,left,cut,controlsAt⟩ := privateBoth h.init ok h.path h.snapshot h.past
  obtain ⟨w,g,right,matchAt,ownersAt⟩ := ownerStage cut c
  have eq (s : S) : labels s (f ++ g) = expected u d s i := by
    rw [expected,←controlsAt s,←ownersAt s]
    exact List.flatMap_append
  exact ⟨w,f ++ g,concat left right,matchAt,eq,.more h (concat left right) matchAt eq⟩

theorem exactPrefix (u : Run a) (init : u.state 0 = World.initial a) (c d : D)
    (n : Nat) (ok : Reads u d n) : ∃ t fs, Coupled u c d n t fs := by
  induction n with
  | zero => exact ⟨_,_,.initial init⟩
  | succ n ih =>
    obtain ⟨v,f,h⟩ := ih (fun i lt => ok i (by omega))
    obtain ⟨t,xs,_,_,_,next⟩ := h.step (ok n (Nat.lt_succ_self n))
    exact ⟨t,f ++ xs,next⟩

theorem pairPrefix {l : Launch} (v : Pair.Trace l) (init : v.state 0 = Pair.initial l)
    (c d : D) (n : Nat) (ok : Reads (v.channel c) d n) :
    ∃ t fs, Coupled (v.channel c) c d n t fs :=
  exactPrefix _ (congrFun init c) c d n ok

theorem clientPrefix (l : Launch) (c d : D) (n : Nat) :
    ∃ t fs, Coupled ((Pair.client l).channel c) c d n t fs :=
  pairPrefix _ rfl c d n (pairReads l c d n)

#assert_proof_axioms Coupled.attempt
#assert_proof_axioms Coupled.actions
#assert_proof_axioms Coupled.step
#assert_proof_axioms exactPrefix
#assert_proof_axioms clientPrefix
end Q1.Progress.CreditBridge.Lift
