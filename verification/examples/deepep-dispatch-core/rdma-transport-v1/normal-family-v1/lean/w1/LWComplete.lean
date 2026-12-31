import LWCompare
import LWFairness

/-! The quantifier order matters. Select a single common cut and one
device graph *before* selecting a source, reader, field or generation.
A second supplied graph is only used for an explicit comparison. -/
namespace Q1.Progress.Output.Dispatch.Late
open CommVerify.DeepEP.Normal Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 32768
set_option maxHeartbeats 5600000

variable {B : Launch} {v : Pair.Trace B} {m n : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}

structure ModelAt (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) (a : Source v n u)
    (q : Supplied u fit h done) : Prop where
  realized : Served u fit h done a
  same : SameGraph u fit h done a q
  model : OutputAt q
  external : ∀ z : Supplied u fit h done, OutputAt z ∧ q.Agree z
  alternative : ∀ {other : Pair.Trace B} {k : Nat} {p : Provider other k}
    {fin : other.Finished k} (z : Supplied u fit p fin), SameInput q z ∧ SameInput z q

theorem modelAt {a : Source v n u} {q : Supplied u fit h done}
    (served : Served u fit h done a) (same : SameGraph u fit h done a q) :
    ModelAt u fit h done a q :=
  ⟨served,same,output q,fun z => ⟨output z,q.agree z⟩,
    fun z => ⟨sameInput q z,sameInput z q⟩⟩

theorem atFinished (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n) :
    ∃ a q, ModelAt u fit h done a q := by
  obtain ⟨a,q,served,same⟩ := available u fit h done
  exact ⟨a,q,modelAt served same⟩

/-- This is about the actual control tape at every time. It does not
claim that separately constructed device graphs are nested. -/
structure ControlAt (v : Pair.Trace B) (m n : Nat) : Prop where
  first : First v m
  firstOnly : ∀ k, First v k → k = m
  bound : m ≤ n
  exactCuts : ∀ k, m ≤ k ↔ v.Finished k
  fixed : Fixed v n
  advance : ProgressTo v m
  replay : ∀ i, CommVerify.replay (Pair.tick B) ((List.range i).map v.offer)
    (Pair.initial B) = some (v.state i)
  supply : ∀ k, Provider v k
  historical : ∀ k, Viability.PairTest .history v (fun _ _ => true) k
  charts : ∀ k, Q1.Progress.Evening.Result v v k
  partialRows : ∀ d r k, Prefix v d r k
  stable : ∀ k, m ≤ k → v.state k = v.state n

theorem controlAt (cut : Cut v n) (fixed : Fixed v n) (ready : Provider v n)
    (first : First v m) : ControlAt v m n := by
  obtain ⟨fair,legal⟩ := (terminal_iff cut.cold).mpr ⟨n,cut.done,ready⟩
  have supply := (prefixes_iff cut.cold).mp legal
  have ok : Q1.Progress.Evening.Controlled v :=
    fun i => (supply (i+1)).accepted i (Nat.lt_succ_self _)
  have le := first.2 n cut.done
  refine ⟨first,fun _ a => a.only first,le,first.iff cut.cold,fixed,
    progressTo cut.cold fair legal first,?_,supply,(retained ready cut.done).2.1,
    Q1.Progress.Evening.specified cut.cold ok fair,prefixSafe cut.cold,?_⟩
  · intro i
    rw [← cut.cold]
    exact v.replay i
  · intro k ge
    exact (first.1.stays k ge).trans (first.1.stays n le).symm

def CompleteRun (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (v : Pair.Trace B) : Prop :=
  ∃ m n, ∃ cut : Cut v n, ∃ ready : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit ready cut.done,
      ControlAt v m n ∧ ModelAt u fit ready cut.done a q ∧
      ∀ k, m ≤ k → ∃ p : Provider v k, ∃ fin : v.Finished k,
        (∃ src graph, ModelAt u fit p fin src graph) ∧
        ∀ z : Supplied u fit p fin, OutputAt z ∧ q.Agree z

theorem finishAt (cut : Cut v n) (fixed : Fixed v n) (ready : Provider v n)
    (first : First v m) {a : Source v n u} {q : Supplied u fit ready cut.done}
    (model : ModelAt u fit ready cut.done a q) : CompleteRun u fit v := by
  have c := controlAt cut fixed ready first
  refine ⟨m,n,cut,ready,a,q,c,model,?_⟩
  intro k le
  have fin := (c.exactCuts k).mp le
  exact ⟨c.supply k,fin,atFinished u fit (c.supply k) fin,fun z => ⟨output z,q.agree z⟩⟩

theorem enrich (r : ReadyAt u fit v) : CompleteRun u fit v := by
  obtain ⟨m,n,cut,first,_,_,fixed,_,p,a,q,served,same,_⟩ := r
  exact finishAt cut fixed p first (modelAt served same : ModelAt u fit p cut.done a q)

theorem necessary (ok : CompleteRun u fit v) :
    v.state 0 = Pair.initial B ∧ v.Fair ∧ ReadsLegal v := by
  obtain ⟨_,n,cut,ready,_⟩ := ok
  exact ⟨cut.cold,(terminal_iff cut.cold).mpr ⟨n,cut.done,ready⟩⟩

#assert_proof_axioms modelAt
#assert_proof_axioms atFinished
#assert_proof_axioms controlAt
#assert_proof_axioms finishAt
#assert_proof_axioms enrich
#assert_proof_axioms necessary
#print axioms enrich
end Q1.Progress.Output.Dispatch.Late
