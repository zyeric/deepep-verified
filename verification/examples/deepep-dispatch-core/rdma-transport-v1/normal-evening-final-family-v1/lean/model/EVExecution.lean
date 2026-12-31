import EVMounted

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

variable (input : DLayout.SharedInput B) (size : ∀ d, Output.Evening.Fits B d)
    (Final : Pair.Trace B → Nat → Prop)

structure Specification (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) : Prop where
  bounded : Contract input size v cold
  prefix0 : ∀ n, Checked v n ↔ ∃ w m, Viability.PairedSame v w n ∧ Final w m
  step : ∀ n c, Checked v n ∧ Unfinished v n c ↔
    ∃ w m, Move v w n c ∧ n < m ∧ Final w m
  attempt : (∀ j, Eight.Holds v j) → ∃ m, Final v m ∧ ∀ j, Final v j → j = m
  duties : (∀ j, Eight.Holds v j) ↔ ∃ m, Final v m
  raw : RetryService v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Final v m
  work : Transit.Scheduled v ∧ SettledSamples v ∧ ReadsLegal v ↔ ∃ m, Final v m
  fixed : ∀ m, Final v m ↔ Financed input size v m

theorem specify (same : ∀ w m, Final w m ↔ Outcome input size w m)
    (cold : v.state 0 = Pair.initial B) : Specification input size Final v cold := by
  have c := contract input size cold
  have eq := exists_congr (fun m => (same v m).symm)
  refine ⟨c,?_,?_,?_,c.duties.trans eq,c.raw.trans eq,c.work.trans eq,
    fun m => (same v m).trans (c.fixed m)⟩
  · intro n
    exact (c.prefix0 n).trans (exists_congr fun w => exists_congr fun m =>
      and_congr_right fun _ => (same w m).symm)
  · intro n choice
    exact (c.move n choice).trans (exists_congr fun w => exists_congr fun m =>
      and_congr_right fun _ => and_congr_right fun _ => (same w m).symm)
  intro duties
  obtain ⟨m,hit,one⟩ := c.attempt duties
  exact ⟨m,(same v m).mpr hit,fun j alt => one j ((same v j).mp alt)⟩

def CallResult (input : DLayout.SharedInput B)
    (Goal : (∀ d, Output.Evening.Fits B d) → Pair.Trace B → Nat → Prop) :=
  (∀ v : Pair.Trace B, ∀ init : v.state 0 = Pair.initial B, OpenCall input v init) ∧
    (Within B ↔ HasPlans input) ∧
    (Within B ↔ ∀ d r, hits B d r 0 + hits B d r 1 ≤ 44739242) ∧
    ∀ cap : Within B,
      (∃ m, Goal cap.fits (Native.Joint.Execute.actual B) m) ∧
      (∀ v : Pair.Trace B, ∀ init : v.state 0 = Pair.initial B,
        Specification input cap.fits (Goal cap.fits) v init) ∧
      ∀ f : Nat → Choice,
        (RetryService (play B f) ∧ SettledSamples (play B f) ∧ Accepted B f ↔
          ∃ m, Goal cap.fits (play B f) m)

theorem withEvidence (Goal : (∀ d, Output.Evening.Fits B d) → Pair.Trace B → Nat → Prop)
    (same : ∀ size w m, Goal size w m ↔ Outcome input size w m) :
    CallResult input Goal := by
  obtain ⟨op,plans,masks,all⟩ := result input
  refine ⟨op,plans,masks,?_⟩
  intro cap
  obtain ⟨⟨m,hit⟩,_,raw⟩ := all cap
  exact ⟨⟨m,(same _ _ _).mpr hit⟩,fun _ => specify input _ _ (same cap.fits),
    fun f => (raw f).trans (exists_congr fun m => (same _ _ m).symm)⟩

/-- No selected end, provider, graph, posting or matching relation is an
input to this theorem. Every realized output and every control relay share
one actual execution at the chosen posting. -/
theorem dispatch : CallResult input (Executed input) :=
  withEvidence input (Executed input) (fun size _ _ => run_iff input size)

#assert_proof_axioms specify
#assert_proof_axioms withEvidence
#assert_proof_axioms dispatch
#print axioms dispatch
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
