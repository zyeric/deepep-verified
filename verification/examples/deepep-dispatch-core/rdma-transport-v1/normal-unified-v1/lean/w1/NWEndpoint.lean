import NWVisible
import NWScan

/-! The device graph is built at m itself. The source exposure test
may demand a later cut, but indexing the graph does not require it.
All reads below use the same chosen graph z. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Consistent Execution)
open Entrance PrefixData
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting Event prefixAt)
open EveningC.SerialCut (program)
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B} {m : Nat}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider v m}
    {fin : v.Finished m} (z : Supplied u fit h fin)

structure Aligned : Prop where
  timing : W2.Full.AllCuts z
  input : BeforeHost z
  all : ∀ k, ∀ p : Posting v, ∀ X : Execution (Event p) Nat,
    Consistent (prefixAt u.bytes h.cold p k) X → Cell X k = Visible z k
  trace : ∀ p : Posting v, ∀ X : Execution (Event p) Nat,
    Consistent (program (_root_.W2.Stream.trace u.bytes h.cold p)) X →
    Run u h.cold X ∧ Cell X = Visible z
  active : ∀ p : Posting v, ∀ X : Execution (Event p) Nat,
    let a := _root_.W2.Stream.trace u.bytes h.cold p
    Consistent (_root_.W2.Mask.program (program a) (_root_.W2.Stream.active a)) X →
    Run u h.cold X ∧ Cell X = Visible z
  computed : ∀ k, Exact (v := v) u k (Visible z k)
  readback : ∀ k, v.Finished k → ∀ d r s t f value,
    (∃ j, Visible z k d r s t j f value) ↔ Lookup.answer z.observers d r s t f = some value
  absent : ∀ k, v.Finished k → ∀ d r s t f,
    (¬ ∃ j a, Visible z k d r s t j f a) ↔ Lookup.answer z.observers d r s t f = none
  both : ∀ d, ∀ x : Direct.Row v d m, ∃ i t l, EvidenceAt z x i t l ∧ BothReads z x i

theorem align (family : W2.Full.AllCuts z) : Aligned z := by
  have e (k : Nat) (p : Posting v) (X : Execution (Event p) Nat)
      (ok : Consistent (prefixAt u.bytes h.cold p k) X) : Cell X k = Visible z k := by
    funext d r s t j f a
    exact propext (visible z family ok)
  refine ⟨family,beforeHost z family,e,?_,?_,?_,fun _ done _ _ _ _ _ _ => maskedAnswer z family done,?_,?_⟩
  · intro p X ok
    have runX := proveRun u h.cold ok
    refine ⟨runX,?_⟩
    funext k
    exact e k p (_root_.W2.Mask.execution X (_root_.W2.Stream.byCut (_root_.W2.Stream.trace u.bytes h.cold p) k)) (runX.history.valid k)
  · intro p X a ok
    have runX := onActive u h.cold ok
    refine ⟨runX,?_⟩
    funext k
    exact e k p (_root_.W2.Mask.execution X (_root_.W2.Stream.byCut a k)) (runX.history.valid k)
  · intro k
    have ok := (logical u h.cold (Posting.now v)).2.1 k
    rw [← e k _ _ ok]
    exact finite u h.cold ok
  · intro k done d r s t f
    constructor
    · intro no
      cases eq : Lookup.answer z.observers d r s t f with
      | none => rfl
      | some a =>
        obtain ⟨j,hit⟩ := (maskedAnswer z family done).mpr eq
        exact False.elim (no ⟨j,a,hit⟩)
    rintro eq ⟨j,a,hit⟩
    have yes := (maskedAnswer z family done).mp ⟨j,hit⟩
    rw [eq] at yes
    contradiction
  intro d x
  obtain ⟨i,t,l,ev,_⟩ := entry z x
  exact ⟨i,t,l,ev,bothReads z x ev⟩

structure Endpoint : Prop where
  progress : ProgressTo v m
  flow : W2.Rise.Flows z
  complete : W2.Full.Complete z
  fitsTime : W2.FitsTime z.source
  schedule : Gate m z
  reads : Joined m z
  data : Aligned z
  carried : ∀ k, ∀ reached : m ≤ k,
    let ready := progress.readings k
    let done := (progress.first.iff h.cold k).mp reached
    Preserved z ready done ∧ Joined m (W2.reindex z ready done)
  prior : ∀ k, ∀ w : Pair.Trace B, ∀ init : w.state 0 = Pair.initial B,
    Viability.PairedSame w v k → Backs init k z
  exact : ∀ k, m ≤ k → Visible z k = specification u

theorem endpoint (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v m) (first : First v m) : Endpoint (W2.Rise.model u fit h first.1) := by
  let q := W2.Rise.model u fit h first.1
  obtain ⟨fair,legal⟩ := (terminal_iff h.cold).mpr ⟨m,first.1,h⟩
  have progress := progressTo h.cold fair legal first
  obtain ⟨flow,complete,times,family,_,_,endAt⟩ := W2.Rise.usable u fit h first.1
  have data := align q family
  refine ⟨progress,flow,complete,times,?_,joined q first,data,
    fun k le => joinedAtCuts u fit q first (progress.readings k) ((first.iff h.cold k).mp le),fun _ _ init same => backs init same q,
    fun k le => ((data.computed k).2.2.2 ((first.iff h.cold k).mp le)).1⟩
  intro k
  have pass : Online.packed v k = (m,.accepted) ↔ m ≤ k :=
    (decision h.cold k m).trans ⟨And.left,fun a => ⟨a,first,h⟩⟩
  have whenDone := (first.iff h.cold k).symm.trans pass.symm
  exact ⟨pass,(endAt k).1.trans whenDone,fun d r i f => ((endAt k).2 d r i f).trans whenDone⟩

#assert_proof_axioms align
#assert_proof_axioms endpoint
#print axioms endpoint
end Q1.Progress.Output.Dispatch.Late.Night
