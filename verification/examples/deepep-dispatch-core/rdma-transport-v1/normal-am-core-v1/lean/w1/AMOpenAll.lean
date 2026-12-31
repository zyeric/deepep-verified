import AMOpenDevice
import AMUnified

/-! Same graph for all cuts k ≤ n of the original run. The chosen
successful continuation w may differ from v starting at n. No causal
family of v is built by substituting a completed graph for its X. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open Entrance
open Q1.Progress.Evening (Provider)
open CommVerify.DeepEP.Normal (Use XWord F)
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream (Issue Ended Event Posting prefixAt byCut)
open EveningC.SerialCut (program)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "maskX" => _root_.W2.Mask.execution

structure Matched (z : Supplied u fit h done) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (le : k ≤ n) (R : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) : Prop where
  original : Slice u cold k R X
  all : Cell X k = Visible z k
  issued : ∀ i : Issue v, ∀ lt : i.start < k, ∀ a : Use, Copied z same cold le R X i lt a
  ended : ∀ e : Ended v, ∀ lt : e.last < k, ∀ a : Use, ∀ b : XWord, ∀ f : F,
    Received z same cold le R X e lt a b f

theorem matched (main : Endpoint z) (same : Viability.PairedSame v w n)
    (le : k ≤ n) (s : Slice u cold k R X) : Matched z same cold le R X :=
  ⟨s,exactAcross cold same le (unorderedFinite u cold s.valid).2 (main.data.computed k),
    copied main same le s,received main same le s⟩

def Preserves (z : Supplied u fit h done) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (R : Event p → Event p → Prop)
    (X : Execution (Event p) Nat) :=
  let a := _root_.W2.Stream.trace u.bytes cold p
  LocalRun u cold R X ∧ Paths u cold R X ∧
    ∀ k, ∀ le : k ≤ n, Matched z same cold le (AM.restricted R (byCut a k)) (maskX X (byCut a k))

theorem preserves (main : Endpoint z) (same : Viability.PairedSame v w n)
    (gen : Generates u cold p R)
    (ok : Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X) :
    Preserves z same cold R X := by
  obtain ⟨run,path⟩ := paths u cold gen ok
  exact ⟨run,path,fun k le => matched main same le (restrict gen ok k)⟩

structure Along (z : Supplied u fit h done) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) : Prop where
  target : AllAt z
  origin : Open u v cold
  forward : ∀ x : Originating v n, toIssue same (toRow same done x) = x
  backward : ∀ y : Positioned w m n, toRow same done (toIssue same y) = y
  finite : ∀ k, ∀ le : k ≤ n, ∀ q : Posting v, ∀ S, ∀ Y : Execution (Event q) Nat,
    Consistent (ordered (prefixAt u.bytes cold q k) S) Y →
      Cell Y k = Visible z k ∧ (Slice u cold k S Y → Matched z same cold le S Y)
  full : ∀ q : Posting v, ∀ S, ∀ Y : Execution (Event q) Nat,
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold q)) S) Y →
      (∀ k, k ≤ n → Cell Y k = Visible z k) ∧
      (Generates u cold q S → Preserves z same cold S Y)
  guardedAll : ∀ q : Posting v, ∀ Y : Execution (Event q) Nat,
    let S := guarded u cold q
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold q)) S) Y →
      Preserves z same cold S Y ∧ FamilyAt u cold S Y
  existsLocal : ∀ q : Posting v,
    let S := links u cold q
    let Y := least (_root_.W2.Stream.trace u.bytes cold q) S
    Preserves z same cold S Y ∧ FamilyAt u cold S Y

theorem along (main : Endpoint z) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) : Along z same cold := by
  refine ⟨allAt z main,openAll u cold,backIssue same done,backRow same done,?_,?_,?_,?_⟩
  · intro k le q S Y ok
    exact ⟨exactAcross cold same le (unorderedFinite u cold ok).2 (main.data.computed k),
      matched main same le⟩
  · intro q S Y ok
    exact ⟨fun k le => exactAcross cold same le ((tables u cold ok).outputs k)
      (main.data.computed k),fun gen => preserves main same gen ok⟩
  · intro q Y S ok
    exact ⟨preserves main same (guardedGenerate u cold q) ok,(guardedRun u cold ok).2.2⟩
  intro q S Y
  have gen := linksGenerate u cold q
  obtain ⟨run,_,fam,_⟩ := leastRun u cold gen (linksSub u cold q)
  exact ⟨preserves main same gen run.valid,fam⟩

variable (u fit cold)

def FirstGraph (same : Viability.PairedSame v w n) (m : Nat) :=
  ∃ ok : Provider w m, ∃ first : First w m,
    let q := W2.Rise.model u fit ok first.1
    let a := W2.Full.Canon.cells u ok.cold m
    let x := Retag.layered fit ok first.1 a
    Along q same cold ∧ ModelAt u fit ok first.1 a x ∧ Retag.Relates fit ok first.1 q x ∧
      Retag.Transport q x

theorem firstGraph_iff (same : Viability.PairedSame v w n) (m : Nat) :
    FirstGraph u fit cold same m ↔ Success u fit w m := by
  constructor
  · rintro ⟨ok,first,graph,rest⟩
    exact ⟨ok,first,graph.target.endpoint,rest⟩
  rintro ⟨ok,first,main,rest⟩
  exact ⟨ok,first,along main same cold,rest⟩

theorem checkedGraph_iff (n : Nat) :
    Checked v n ↔ ∃ w m, ∃ same : Viability.PairedSame v w n, FirstGraph u fit cold same m := by
  constructor
  · intro ok
    obtain ⟨w,m,same,progress⟩ := (extension_iff cold n).mp ok
    exact ⟨w,m,same,(firstGraph_iff u fit cold same m).mpr
      (Night.build u fit (progress.readings m) progress.first)⟩
  rintro ⟨w,m,same,_,_,graph,_⟩
  exact (extension_iff cold n).mpr ⟨w,m,same,graph.target.endpoint.progress⟩

theorem moveGraph_iff (n : Nat) (c : D) :
    Checked v n ∧ Unfinished v n c ↔
    ∃ w m i, ∃ step : Move v w n c, FirstGraph u fit cold step.1 m ∧
      FirstChange (w.channel c).cut n i ∧ i < m ∧ Native.Joint.Advance w c i := by
  constructor
  · intro ok
    obtain ⟨w,m,i,step,prog,first,lt,adv⟩ := (escape_iff cold n c).mp ok
    exact ⟨w,m,i,step,(firstGraph_iff u fit cold step.1 m).mpr
      (Night.build u fit (prog.readings m) prog.first),first,lt,adv⟩
  rintro ⟨w,m,i,step,⟨_,_,graph,_⟩,first,lt,adv⟩
  exact (escape_iff cold n c).mpr
    ⟨w,m,i,step,graph.target.endpoint.progress,first,lt,adv⟩

#assert_proof_axioms matched
#assert_proof_axioms preserves
#assert_proof_axioms along
#assert_proof_axioms firstGraph_iff
#assert_proof_axioms checkedGraph_iff
#assert_proof_axioms moveGraph_iff
#print axioms checkedGraph_iff
#print axioms moveGraph_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
