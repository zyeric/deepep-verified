import AMOpenCompare
import AMOpenAll

/-! First fix a successful continuation of a checked control prefix
and its device graph z. For each due posting choose a single q before
the original execution is known. A single full X is then transported
to a single full logical Y on that continuation. Every observed cut
uses their actual masks. The device comparison follows Linked and
Matched, not a total event bijection between Y and z. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open Entrance
open Q1.Progress.Evening (Provider)
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream (Event Posting byCut)
open EveningC.SerialCut (program)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q : Posting w}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {same : Viability.PairedSame v w n}
local notation "maskX" => _root_.W2.Mask.execution

structure Lift (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (X : Execution (Event p) Nat) (Y : Execution (Event q) Nat) : Prop where
  original : SamePrefix u cold h.cold n X Y
  continuation : Linked z (flow u h.cold q) Y
  calendar : FamilyAt u h.cold (flow u h.cold q) Y ↔ InOrder u cold n X
  cells : ∀ k, k ≤ n → Cell X k = Cell Y k ∧ Cell X k = Visible z k

theorem lifted (main : Endpoint z) (kept : Keeps same p q) (s : Slice u cold n R X) :
    Lift z n cold X (stitch u cold h.cold n q X) := by
  have data := samePrefix s kept h.cold
  have result := linked z main (generatedFlow u h.cold q) (stitchValid s kept h.cold)
  refine ⟨data,result,stitchFamily s kept h.cold,?_⟩
  intro k le
  have eq := data.cells same le
  exact ⟨eq,eq.trans (congrFun result.cells k)⟩

theorem liftedRun (main : Endpoint z) (kept : Keeps same p q)
    (gen : Generates u cold p R)
    (ok : Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X) :
    let a := _root_.W2.Stream.trace u.bytes cold p
    let Y := stitch u cold h.cold n q (maskX X (byCut a n))
    Lift z n cold X Y ∧ (FamilyAt u cold R X → FamilyAt u h.cold (flow u h.cold q) Y) := by
  have pair := lifted main kept (restrict gen ok n)
  have cal := pair.calendar.trans (orderMask u cold n X)
  refine ⟨⟨unmask pair.original,pair.continuation,cal,pair.cells⟩,?_⟩
  intro family
  have clock := (paths u cold gen ok).1.clock.mp family
  exact cal.mpr (fun i j a b edge => clock i j a.1 b.1 edge)

theorem shorter (same : Viability.PairedSame v w n) (le : k ≤ n) :
    Viability.PairedSame v w k :=
  ⟨same.1,fun _ lt => same.2 _ (Nat.lt_of_lt_of_le lt le)⟩

structure Transfers (z : Supplied u fit h done) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (q : Posting w) : Prop where
  finite : ∀ k, ∀ le : k ≤ n, ∀ R, ∀ X : Execution (Event p) Nat,
    Slice u cold k R X → Matched z same cold le R X ∧
      ∃ Y : Execution (Event q) Nat, Lift z k cold X Y
  whole : ∀ R, ∀ X : Execution (Event p) Nat,
    Generates u cold p R →
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X →
      Preserves z same cold R X ∧ ∃ Y : Execution (Event q) Nat,
        Lift z n cold X Y ∧ (FamilyAt u cold R X → FamilyAt u h.cold (flow u h.cold q) Y)
  guardedAll : ∀ X : Execution (Event p) Nat,
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) (guarded u cold p)) X →
      ∃ Y : Execution (Event q) Nat, Lift z n cold X Y ∧ FamilyAt u h.cold (flow u h.cold q) Y

theorem transfers (main : Endpoint z) (kept : Keeps same p q)
    (cold : v.state 0 = Pair.initial B) : Transfers z same cold p q := by
  constructor
  · intro k le R X s
    have part := (record_iff u cold h.cold (shorter same le)).mp (records u cold h.cold kept le)
    exact ⟨matched main same le s,_,lifted main part s⟩
  · intro R X gen ok
    exact ⟨preserves main same gen ok,_,liftedRun main kept gen ok⟩
  intro X ok
  obtain ⟨pair,carry⟩ := liftedRun main kept (guardedGenerate u cold p) ok
  exact ⟨_,pair,carry (guardedRun u cold ok).2.2⟩

/-- Necessity uses an actual least execution of the original graph,
and only the preserved active records of its proposed image. -/
theorem dueTransfers_iff (main : Endpoint z) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) :
    Due p n ↔ ∃ q : Posting w, Transfers z same cold p q := by
  constructor
  · exact fun paid => ⟨renew same paid,transfers main (renewed same paid) cold⟩
  rintro ⟨q,total⟩
  have gen := linksGenerate u cold p
  obtain ⟨run,_,_,_⟩ := leastRun u cold gen (linksSub u cold p)
  obtain ⟨_,_,pair,_⟩ := total.whole _ _ gen run.valid
  exact (dueRecords_iff u cold h.cold same done p).mpr ⟨q,pair.original.records⟩

theorem checkedLift_iff (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Checked v n ↔
      ∃ w m, ∃ same : Viability.PairedSame v w n, ∃ ok : Provider w m, ∃ first : First w m,
        let z := W2.Rise.model u fit ok first.1
        let a := W2.Full.Canon.cells u ok.cold m
        let x := Retag.layered fit ok first.1 a
        Along z same cold ∧ ModelAt u fit ok first.1 a x ∧ Retag.Relates fit ok first.1 z x ∧
          Retag.Transport z x ∧
          ∀ p : Posting v, Due p n ↔ ∃ q : Posting w, Transfers z same cold p q := by
  rw [checkedGraph_iff u fit cold n]
  constructor
  · rintro ⟨w,m,same,ok,first,base,model,relation,transport⟩
    exact ⟨w,m,same,ok,first,base,model,relation,transport,
      dueTransfers_iff base.target.endpoint same cold⟩
  rintro ⟨w,m,same,ok,first,base,model,relation,transport,_⟩
  exact ⟨w,m,same,ok,first,base,model,relation,transport⟩

#assert_proof_axioms lifted
#assert_proof_axioms liftedRun
#assert_proof_axioms shorter
#assert_proof_axioms transfers
#assert_proof_axioms dueTransfers_iff
#assert_proof_axioms checkedLift_iff
#print axioms liftedRun
#print axioms checkedLift_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
