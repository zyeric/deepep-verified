import AHFinite

/-! One coherent growing history, also across all finite cuts of a
possibly infinite schedule. The construction makes a choice only for
F2 microsteps; it never chooses B actions, values or completion times. -/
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


structure Point (u : Run a) (c d : D) (n : Nat) where
  atCut : P
  frames : List Global
  paired : Coupled u c d n atCut frames

def Follows (p : Point u c d i) (q : Point u c d (i+1)) :=
  ∃ xs, q.frames = p.frames ++ xs ∧ Segment a c d p.atCut q.atCut xs ∧
    ∀ s, labels s xs = expected u d s i

theorem Point.advance (p : Point u c d i) (ok : ReadAt u d i) :
    ∃ q : Point u c d (i+1), Follows p q := by
  obtain ⟨t,xs,steps,_,effect,paired⟩ := p.paired.step ok
  exact ⟨⟨t,p.frames ++ xs,paired⟩,xs,rfl,steps,effect⟩

noncomputable def grow (u : Run a) (init : u.state 0 = World.initial a)
    (c d : D) (ok : ∀ i, ReadAt u d i) : (i : Nat) → Point u c d i
  | 0 => ⟨cold a c d,[],.initial init⟩
  | i+1 => ((grow u init c d ok i).advance (ok i)).choose

structure Stream (u : Run a) (c d : D) where
  point : ∀ i, Point u c d i
  initial : (point 0).atCut = cold a c d ∧ (point 0).frames = []
  follows : ∀ i, Follows (point i) (point (i+1))

noncomputable def stream (u : Run a) (init : u.state 0 = World.initial a)
    (c d : D) (ok : ∀ i, ReadAt u d i) : Stream u c d :=
  ⟨grow u init c d ok,⟨rfl,rfl⟩,fun i => ((grow u init c d ok i).advance (ok i)).choose_spec⟩

theorem Stream.later (h : Stream u c d) (le : i ≤ n) :
    ∃ rest, (h.point n).frames = (h.point i).frames ++ rest ∧
      Segment a c d (h.point i).atCut (h.point n).atCut rest := by
  induction le with
  | refl => exact ⟨[],(List.append_nil _).symm,.initial⟩
  | @step n _ ih =>
    obtain ⟨f,eq,path⟩ := ih
    obtain ⟨g,more,step,_⟩ := h.follows n
    exact ⟨f ++ g,by rw [more,eq,List.append_assoc],concat path step⟩

theorem streamIff (u : Run a) (init : u.state 0 = World.initial a) (c d : D) :
    Nonempty (Stream u c d) ↔ ∀ i, ReadAt u d i := by
  constructor
  · rintro ⟨series⟩ i
    exact (series.point (i+1)).paired.reads i (Nat.lt_succ_self i)
  exact fun ok => ⟨stream u init c d ok⟩

noncomputable def real (l : Launch) (c d : D) : Stream ((Pair.client l).channel c) c d :=
  stream _ rfl c d (fun i => pairReads l c d (i+1) i (Nat.lt_succ_self _))

theorem seriesClient (l : Launch) :
    ∃ n, (Pair.client l).Finished n ∧
      (∀ c i, Verdict ((Pair.client l).channel c) c i) ∧
      (∀ c d, let h := real l c d
        (∀ i, Follows (h.point i) (h.point (i+1))) ∧
        ∀ s j q, j < (l.slice c).total d s → q < j → q % 4 = j % 4 →
          ∃ i, Landing ((Pair.client l).channel c) c d s n i j q (h.point n).frames) := by
  obtain ⟨n,done⟩ := (Pair.runLaunch l).2
  refine ⟨n,done,fun c i => verdict _ rfl c i,?_⟩
  intro c d h
  exact ⟨h.follows,fun s _ _ =>
    (h.point n).paired.result (pairReads l c d n) (done.complete c) s⟩

#assert_proof_axioms Stream.later
#assert_proof_axioms streamIff
#assert_proof_axioms seriesClient
end Q1.Progress.CreditBridge.Lift
