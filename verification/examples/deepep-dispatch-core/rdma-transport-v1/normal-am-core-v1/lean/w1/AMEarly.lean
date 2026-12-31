import AMAcross
import NWUnified
import LWExample

/-! A lawful, populated counterexample to detecting acceptance from
the entire history of output writes. One execution stays pending, and
another keeps its arbitrarily long prefix and succeeds. In the latter
execution the same device graph already displays all the cells strictly
before the host samples enter. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open Q1.Progress.Evening (Provider)
open CommVerify.DeepEP.Normal (Q F)
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Event)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {n m : Nat}
    {h : Provider v m} {done : v.Finished m}

structure Early (z : Supplied u fit h done) (n : Nat) : Prop where
  prior : n < m
  endpoint : Endpoint z
  all : Visible z n = specification u
  stable : ∀ k, n ≤ k → Visible z k = Visible z n
  gate : ∀ k d r j f, W2.Full.prefixAt z k (z.observers.host d r j f) ↔ m ≤ k
  rows : ∀ d r s t, wants B d r s t →
    ∃ x : Direct.Row v d m, x.r = r ∧ x.item.key B = (s,t) ∧
      (∀ f, Visible z n d r s t (x.item.row B d r) f ((u.bytes d).value x f)) ∧
      ∃ i stamp l, EvidenceAt z x i stamp l ∧ BothReads z x i

theorem early {z : Supplied u fit h done} (main : Endpoint z)
    (lt : n < m) (full : Visible z n = specification u) : Early z n := by
  refine ⟨lt,main,full,?_,?_,?_⟩
  · intro k le
    have self : Viability.PairedSame v v n := ⟨rfl,fun _ _ => rfl⟩
    exact (fullAcross h.cold self le (main.data.computed n) full
      (main.data.computed k)).trans full.symm
  · intro k d r j f
    exact ((main.schedule k).2.2 d r j f).trans (main.schedule k).1
  intro d r s t wanted
  obtain ⟨e,a,key⟩ := Output.allTokens h.cold done.complete wanted
  let x : Direct.Row v d m := ⟨r,e,a⟩
  refine ⟨x,rfl,key,?_,main.data.both d x⟩
  intro f
  rw [full]
  refine ⟨a.source.trans (congrArg some key),?_⟩
  have eq : (u.bytes d).value x f = Q.spec ((u.bytes d).input r)
      (e.key B).1 (e.key B).2 f := rfl
  rw [key] at eq
  exact eq.symm

/-- The graph is selected before asking for either trace's posting,
execution, or time. The universal equalities compare output histories
only. The host events refer exclusively to the successful graph. -/
def Fork (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (v : Pair.Trace B) (n : Nat) :=
  ∃ w m, ∃ ok : Provider w m, ∃ first : First w m,
    let z := W2.Rise.model u fit ok first.1
    Move v w n 1 ∧ Success u fit w m ∧ Early z n ∧
      (∀ p : Posting v, ∀ X : Execution (Event p) Nat,
        (∀ k, Exact (v := v) u k (Cell X k)) → Cell X = Visible z) ∧
      (∀ p : Posting w, ∀ X : Execution (Event p) Nat,
        (∀ k, Exact (v := w) u k (Cell X k)) → Cell X = Visible z)

theorem forkOfFull (legal : Provider v n) (busy : Unfinished v n 1)
    {A : Nat → Table} (cells : ∀ k, Exact (v := v) u k (A k))
    (full : A n = specification u) (fit : ∀ d, Output.Evening.Fits B d) :
    Fork u fit v n := by
  obtain ⟨w,m,i,step,progress,change,lt,_⟩ := escape legal busy
  let ok := progress.readings m
  let z := W2.Rise.model u fit ok progress.first.1
  have main : Endpoint z := Night.endpoint u fit ok progress.first
  have eq : A = Visible z := historyAcross legal.cold step.1 cells full main.data.computed
  have ready : Visible z n = specification u := (congrFun eq n).symm.trans full
  refine ⟨w,m,ok,progress.first,step,Night.build u fit ok progress.first,
    early main (Nat.lt_of_le_of_lt change.1 lt) ready,?_,?_⟩
  · intro p X good
    have self : Viability.PairedSame v v n := ⟨rfl,fun _ _ => rfl⟩
    exact (historyAcross legal.cold self cells full good).symm.trans eq
  intro p X good
  exact (historyAcross legal.cold step.1 cells full good).symm.trans eq

/-- Canonical output from one concrete, globally consistent execution.
Both traces use the same posting policy and input. -/
def timeline (u : DLayout.SharedInput B) (v : Pair.Trace B)
    (cold : v.state 0 = Pair.initial B) : Nat → Table :=
  Cell (EveningC.SerialCut.execution (_root_.W2.Stream.trace u.bytes cold (Posting.now v)))

theorem timelineExact (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B) :
    ∀ k, Exact (v := v) u k (timeline u v cold k) :=
  ((allRuns u cold).2 (Posting.now v)).2.1.outputs

theorem waitingFull (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (left : LeftOnly B) :
    let bad := Overlooked.run B
    ReadsLegal bad ∧ SettledSamples bad ∧ ¬ RetryService bad ∧
      (∀ fuel, Online.packed bad fuel = (fuel,.pending)) ∧
      (¬ ∃ m, Success u fit bad m) ∧
      ∃ t, ∀ n, t ≤ n → timeline u bad rfl n = specification u ∧ Fork u fit bad n := by
  let bad := Overlooked.run B
  have cold : bad.state 0 = Pair.initial B := rfl
  obtain ⟨legal,settled,miss,fair,never,_⟩ := Overlooked.contrast u fit
  have no : ¬ RetryService bad := fun retry => (retry_iff bad).mp retry miss
  have unfair : ¬ bad.Fair := by
    intro served
    obtain ⟨m,done⟩ := bad.actualFinish cold served
    exact never m done
  refine ⟨legal,settled,no,(PrefixData.allPending u fit cold).mp
    ((PrefixData.gap u fit cold).mpr ⟨legal,unfair⟩),
    fun winner => no ((criterion u fit cold).mpr winner).1,?_⟩
  obtain ⟨t,after⟩ := fair.terminates
  refine ⟨t,?_⟩
  intro n le
  have a := timelineExact u cold
  have full := earlyFull cold left (after n le) (a n)
  exact ⟨full,forkOfFull ((prefixes_iff cold).mp legal n) (Overlooked.busy B n) a full fit⟩

/-- Even if legality and sample convergence are promised, deciding
eventual success from canonical cells alone is impossible. The client
can inspect the entire infinite sequence and need not be computable. -/
theorem noTableTest (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (left : LeftOnly B) (test : (Nat → Table) → Prop) :
    ¬ ∀ v : Pair.Trace B, ∀ cold : v.state 0 = Pair.initial B,
      ReadsLegal v → SettledSamples v →
        (test (timeline u v cold) ↔ ∃ m, Success u fit v m) := by
  intro rule
  obtain ⟨legal,settled,_,_,loss,t,after⟩ := waitingFull u fit left
  obtain ⟨w,m,ok,first,_,win,_,a,b⟩ := (after t (Nat.le_refl _)).2
  have data := (criterion u fit ok.cold).mpr ⟨m,win⟩
  let x := EveningC.SerialCut.execution (_root_.W2.Stream.trace u.bytes
    (v := Overlooked.run B) rfl (Posting.now (Overlooked.run B)))
  let y := EveningC.SerialCut.execution (_root_.W2.Stream.trace u.bytes ok.cold (Posting.now w))
  have leftEq := a (Posting.now (Overlooked.run B)) x (timelineExact (v := Overlooked.run B) u rfl)
  have rightEq := b (Posting.now w) y (timelineExact u ok.cold)
  have eq : timeline u (Overlooked.run B) rfl = timeline u w ok.cold :=
    leftEq.trans rightEq.symm
  apply loss
  apply (rule (Overlooked.run B) rfl legal settled).mp
  rw [eq]
  exact (rule w ok.cold data.2.2 data.2.1).mpr ⟨m,win⟩

#assert_proof_axioms early
#assert_proof_axioms forkOfFull
#assert_proof_axioms timelineExact
#assert_proof_axioms waitingFull
#assert_proof_axioms noTableTest
#print axioms noTableTest
end Q1.Progress.Output.Dispatch.Late.Night.AM
