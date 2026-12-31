import EAActual
import EABacked

/-! Same-clock consumption at any cut. Future fairness is not needed
to get read histories or the finite F2 charts below. -/
namespace Q1.Progress.Evening
open Native.Joint CreditBridge CreditBridge.Lift Viability
variable {l : Launch} {v : Pair.Trace l} {n : Nat}

structure Provider (v : Pair.Trace l) (n : Nat) : Prop where
  cold : v.state 0 = Pair.initial l
  accepted : Reach v n
  words : Backed v n
  atCut : AtTime v n
  histories : ∀ c d, Reads (v.channel c) d n
  exact : ∀ c d, Exact (v.channel c) c d n
  family : Nonempty (Charts v every n)

theorem provide (init : v.state 0 = Pair.initial l) (ok : Full v n) : Provider v n := by
  obtain ⟨pre,hist⟩ := (full_iff init n).mp ok
  exact ⟨init,pre,hist,safeAt v init n,reads pre,
    fun c d => (iffReads _ (congrFun init c) c d n).mpr (reads pre c d),charts init pre⟩

theorem provideCurrent (init : v.state 0 = Pair.initial l) (h : Current v n) : Provider v n :=
  provide init (full_current init h)

theorem actual (l : Launch) (n : Nat) : Provider (Execute.actual l) n :=
  provideCurrent rfl (actualCurrent l n)

theorem client (l : Launch) (n : Nat) : Provider (Pair.client l) n :=
  provideCurrent rfl (clientCurrent l n)

theorem finalAt (l : Launch) (n : Nat) :
    Result (Execute.actual l) (Execute.actual l) n ∧
      Eventually (fun i => Provider (Execute.actual l) i ∧ CompleteHistory (Execute.actual l) i) := by
  have h : Controlled (Execute.actual l) :=
    fun i => (actual l (i+1)).accepted i (Nat.lt_succ_self _)
  have r := Evening.specified rfl h (Execute.fair l) n
  obtain ⟨t,late⟩ := r.finish
  exact ⟨r,t,fun i hi => ⟨actual l i,late i hi⟩⟩

#assert_proof_axioms provide
#assert_proof_axioms actual
#assert_proof_axioms finalAt
end Q1.Progress.Evening
