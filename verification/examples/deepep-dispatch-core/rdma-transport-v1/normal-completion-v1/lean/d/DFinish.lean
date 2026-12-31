import DFinite

/-! Control hypotheses before building a plan. The same execution is
retained even when computing the first completed cut. The full-word
monitor is not inferred from F2 history alone. -/
namespace Q1.Progress.Output.Dispatch
open CreditBridge.Lift
open Q1.Progress.Evening (Provider Backed Full)
set_option maxRecDepth 32768
set_option maxHeartbeats 2100000
variable {B : Launch} {v : Pair.Trace B} {n : Nat}

/-- At completion, A's exact full-word gate can be factored into the
all-word obligation and the two B inputs. The non-control words must
still be justified. -/
theorem fullAt (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    Full v n ↔ Backed v n ∧ ∀ d, Output.Evening.Reads v n d := by
  constructor
  · intro ok
    have h := Q1.Progress.Evening.provide cold ok
    exact ⟨h.words,compatible h⟩
  · rintro ⟨words,b⟩
    obtain ⟨tr⟩ := (finite_iff cold done).mpr (fun c d => (b d).control c)
    exact (Q1.Progress.Evening.full_iff cold n).mpr
      ⟨(Q1.Progress.Evening.maximal cold n).mpr
        ⟨v,⟨rfl,fun _ _ => rfl⟩,terminalFair done,fun c d => ⟨tr c d⟩⟩,words⟩

theorem monitored (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    Full v n ↔ Backed v n ∧ ∀ k, Viability.PairTest .history v (fun _ _ => true) k := by
  constructor
  · intro ok
    have h := Q1.Progress.Evening.provide cold ok
    exact ⟨h.words,(viable_iff cold done).mpr h.histories⟩
  · rintro ⟨words,tests⟩
    have reads := (viable_iff cold done).mp tests
    exact (fullAt cold done).mpr ⟨words,fun d =>
      ⟨fun c => reads c d,backing words,fun c => queue words c d⟩⟩

def First (v : Pair.Trace B) (n : Nat) : Prop :=
  v.Finished n ∧ ∀ m, v.Finished m → n ≤ m

theorem earliest (finished : v.Finished n) : ∃ m, First v m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prev : ∃ k, k < n ∧ v.Finished k
    · obtain ⟨k,lt,ok⟩ := prev
      exact ih k lt ok
    · exact ⟨n,finished,fun m hm => Nat.le_of_not_lt (fun lt => prev ⟨m,lt,hm⟩)⟩

theorem First.only {m : Nat} (x : First v n) (y : First v m) : n = m :=
  Nat.le_antisymm (x.2 _ y.1) (y.2 _ x.1)

theorem First.iff (x : First v n) (cold : v.state 0 = Pair.initial B) (m : Nat) :
    n ≤ m ↔ v.Finished m :=
  ⟨Native.persists v cold x.1,x.2 m⟩

/-- No supplied completion or selected end state. Use this trajectory's
own fairness and request monitor. Do not call a suffix constructor. -/
theorem chooseCut (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (ok : ∀ k, Full v k) :
    ∃ n, First v n ∧ (∀ m, n ≤ m ↔ v.Finished m) ∧
      (∀ m, n ≤ m → Cut v m ∧ Provider v m ∧ v.state m = v.state n) ∧
      (∀ k, Viability.PairTest .history v (fun _ _ => true) k) ∧
      Nonempty (Streams v) := by
  obtain ⟨_,finish⟩ := v.actualFinish cold fair
  obtain ⟨m,x⟩ := earliest finish
  have supply := fun i => Q1.Progress.Evening.provide cold (ok i)
  exact ⟨m,x,x.iff cold,fun k le => ⟨atCut cold ((x.iff cold k).mp le),supply k,x.1.stays k le⟩,
    ((monitored cold x.1.complete).mp (ok m)).2,(finite_iff cold x.1.complete).mpr (supply m).histories⟩

#assert_proof_axioms fullAt
#assert_proof_axioms monitored
#assert_proof_axioms earliest
#assert_proof_axioms First.only
#assert_proof_axioms First.iff
#assert_proof_axioms chooseCut
#print axioms chooseCut
end Q1.Progress.Output.Dispatch
