import AHColumnMotion

/-! Standalone finite and stream API. The timestamp of a label is not
inferred from its final value. Identify the exact attempted interval on
every coupled history through that step. A broken prefix still has its
native tape, receipt and the original triggering command. -/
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


def InInterval (u : Run a) (c d : D) (s : S) (i : Nat) (f : List Global) (b : Tag) :=
  ∃ x before y chunk suffix,
    Coupled u c d i x before ∧ Segment a c d x y chunk ∧
    f = before ++ chunk ++ suffix ∧
    (∀ r, labels r chunk = expected u d r i) ∧
    ∃ j : Fin chunk.length, b ∈ tags s (chunk.get j).action ∧
      Act (link a c d) (a.policy d)
        (chunk.get j).before (chunk.get j).action (chunk.get j).after

theorem inInterval (run : Coupled u c d n t fs) (lt : i < n) (present : b ∈ expected u d s i) :
    InInterval u c d s i fs b := by
  obtain ⟨x,before,y,chunk,suffix,old,steps,eq,_,_,cat⟩ := run.attempt lt
  have actual : b ∈ labels s chunk := by rw [eq]; exact present
  obtain ⟨frame,inside,found⟩ := List.mem_flatMap.mp actual
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp inside
  exact ⟨x,before,y,chunk,suffix,old,steps,cat,eq,j,found,steps.edge_at j⟩

structure Motion (u : Run a) (c d : D) (s : S) (i : Nat) : Prop where
  actual : World.tick a (u.offer i) (u.state i) = some (u.state (i+1))
  changed : column a (u.state i) c d s ≠ column a (u.state (i+1)) c d s
  nonempty : ∃ b, b ∈ expected u d s i
  evidence : ∀ b, b ∈ expected u d s i → Tells u d s i b ∧
    ∀ n, i < n → (∃ k, k < n ∧ Breaks u d k) ∨
      (Exact u c d n ∧ ∀ t f, Coupled u c d n t f → InInterval u c d s i f b)

theorem motion (cold : u.state 0 = World.initial a)
    (change : column a (u.state i) c d s ≠ column a (u.state (i+1)) c d s) :
    Motion u c d s i := by
  obtain ⟨b,mem,_⟩ := moves change
  refine ⟨u.step i,change,⟨b,mem⟩,?_⟩
  intro b mem
  refine ⟨tells mem,?_⟩
  intro n lt
  rcases dichotomy u cold c d n with ok|broken
  · exact .inr ⟨ok,fun _ _ p => inInterval p lt mem⟩
  exact .inl broken

theorem Motion.located (x : Motion u c d s i) (run : Coupled u c d n t fs) (lt : i < n) :
    ∃ b, b ∈ expected u d s i ∧ InInterval u c d s i fs b := by
  obtain ⟨b,mem⟩ := x.nonempty
  exact ⟨b,mem,inInterval run lt mem⟩

theorem Certified.change {l : Launch} {p : List Attempt} {x y : World} {a' : Attempt}
    (prior : Certified l c p x) (run : World.tick (l.slice c) a' x = some y)
    (different : column (l.slice c) x c d s ≠ column (l.slice c) y c d s) :
    Certified l c (p ++ [a']) y ∧
      ∀ w : Run (l.slice c), Continues w (p ++ [a']) → Motion w c d s p.length := by
  refine ⟨prior.step run,?_⟩
  intro w same
  have left := shorter same (show p <+: p ++ [a'] from ⟨[a'],rfl⟩)
  have before := (prior.toChecked.actual w p.length left.1 left.2).1
  have after := ((prior.step run).toChecked.actual w _ same.1 same.2).1
  rw [List.length_append,List.length_singleton] at after
  exact motion same.1 (by rw [before,after]; exact different)

#assert_proof_axioms motion
#assert_proof_axioms inInterval
#assert_proof_axioms Certified.change
#print axioms Certified.change
end Q1.Progress.CreditBridge.Lift
