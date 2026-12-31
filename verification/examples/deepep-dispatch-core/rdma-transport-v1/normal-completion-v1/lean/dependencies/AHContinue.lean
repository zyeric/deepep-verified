import AHOffer
import AHSameBill

/-! The recovered suffix preserves every earlier choice and the
specific already chosen F2 history. From one and the same B completion
time, any such extension supports the full credit and reader proof. -/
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


namespace Recovery
variable {l : Launch} {v' w' : Pair.Trace l}

noncomputable def continueFrom (path : Coupled u c d n t fs) (ok : ∀ i, ReadAt u d i) :
    (k : Nat) → Point u c d (n+k)
  | 0 => ⟨t,fs,path⟩
  | k+1 => ((continueFrom path ok k).advance (ok (n+k))).choose

structure Extension (u : Run a) (c d : D) (n : Nat) (t : P) (fs : List Global) where
  point : ∀ k, Point u c d (n+k)
  start : (point 0).atCut = t ∧ (point 0).frames = fs
  grows : ∀ k, Follows (point k) (point (k+1))

noncomputable def extend (path : Coupled u c d n t fs) (ok : ∀ i, ReadAt u d i) :
    Extension u c d n t fs :=
  ⟨continueFrom path ok,⟨rfl,rfl⟩,fun k =>
    ((continueFrom path ok k).advance (ok (n+k))).choose_spec⟩

theorem Extension.kept (h : Extension u c d n t fs) (k : Nat) :
    ∃ xs, (h.point k).frames = fs ++ xs ∧ Segment a c d t (h.point k).atCut xs := by
  induction k with
  | zero =>
    refine ⟨[],by rw [h.start.2,List.append_nil],?_⟩
    rw [h.start.1]; exact .initial
  | succ j ih =>
    obtain ⟨f,eq,path⟩ := ih
    obtain ⟨g,cat,right,_⟩ := h.grows j
    exact ⟨f ++ g,by rw [cat,eq,List.append_assoc],concat path right⟩

def Terminal (u : Run a) (c d : D) (n k : Nat) (p : Point u c d (n+k)) :=
  Completed u c d (n+k) p.atCut p.frames ∧
    ∀ s j q, j < a.total d s → q < j → q%4 = j%4 →
      ∃ i, Detailed u c d s (n+k) i j q p.frames ∧
        ∀ r, Generations u c d s r (n+k) i j q p.frames

theorem Extension.complete (h : Extension u c d n t fs) (done : Complete a (u.cut (n+k))) :
    Terminal u c d n k (h.point k) := by
  have combined := (h.point k).paired.completed done
  exact ⟨combined,fun _ _ _ => Completed.all combined⟩

structure Resumed (v w : Pair.Trace l) (n : Nat) : Prop where
  cold : w.state 0 = Pair.initial l
  preserved : SamePrefix v w n
  fair : w.Fair
  safe : ∀ c i, Verdict (w.channel c) c i
  stream : ∀ c d, Nonempty (Stream (w.channel c) c d)
  retained : ∀ c d t fs, Coupled (v.channel c) c d n t fs →
    Nonempty (Extension (w.channel c) c d n t fs)
  finalTime : ∃ k, 0 < k ∧ w.Finished (n+k) ∧ ∀ c d t fs,
    Coupled (v.channel c) c d n t fs →
      ∀ h : Extension (w.channel c) c d n t fs,
        ∃ xs, (h.point k).frames = fs ++ xs ∧ Segment (l.slice c) c d t (h.point k).atCut xs ∧
          Terminal (w.channel c) c d n k (h.point k)

theorem Resumed.necessary (h : Resumed v' w' n) : Admissible v' n := by
  obtain ⟨k,_,done,_⟩ := h.finalTime
  apply must h.preserved (Nat.le_add_right n k) done
  intro c d
  obtain ⟨series⟩ := h.stream c d
  exact ⟨_,_,(series.point _).paired⟩

theorem resumedOfReads (start : v'.state 0 = Pair.initial l)
    (same : SamePrefix v' w' n) (fair : w'.Fair)
    (done : ∃ m, n < m ∧ w'.Finished m) (reads : ∀ c d i, ReadAt (w'.channel c) d i) :
    Resumed v' w' n := by
  have cold := same.1.symm.trans start
  refine ⟨cold,same,fair,allCuts _ cold,fun c d => ⟨Lift.stream _ (congrFun cold c) c d (reads c d)⟩,
    fun c d _ _ h => ⟨extend (h.transfer (same.channel c)) (reads c d)⟩,?_⟩
  obtain ⟨m,lt,endAt⟩ := done
  let k := m-n
  have eq : n+k = m := by unfold k; omega
  have finalTime : w'.Finished (n+k) := eq.symm ▸ endAt
  refine ⟨k,by unfold k; omega,finalTime,?_⟩
  intro c d p f _ series
  obtain ⟨xs,cat,steps⟩ := series.kept k
  exact ⟨xs,cat,steps,series.complete (finalTime.complete c)⟩

theorem Padded.sufficient (latest : Padded w' n) (start : v'.state 0 = Pair.initial l)
    (same : SamePrefix v' w' n) (fair : w'.Fair)
    (done : ∃ m, n < m ∧ w'.Finished m) (ok : Admissible v' n) : Resumed v' w' n :=
  resumedOfReads start same fair done (latest.every start same ok)

#assert_proof_axioms Extension.kept
#assert_proof_axioms Resumed.necessary
#assert_proof_axioms Padded.sufficient
end Recovery
end Q1.Progress.CreditBridge.Lift
