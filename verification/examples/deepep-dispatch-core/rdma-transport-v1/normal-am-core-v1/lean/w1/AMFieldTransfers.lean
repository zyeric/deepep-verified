import AMFieldLift

/-! One posting q suffices for all full field executions and for
all independent cut executions. The posting criterion is unchanged
even for a prescribed q. The two orders need no different suffix. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut)
open Q1.Progress.Evening (Provider)
open Entrance
open Cross (Due Keeps)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
local notation "maskP" => _root_.W2.Mask.program

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {q : Posting w} {same : Viability.PairedSame v w n}

structure Transfers (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (q : Posting w) : Prop where
  finite : ∀ k, k ≤ n → ∀ R, ∀ X : Execution (Event p) Nat,
    let s := _root_.W2.Stream.trace u.bytes cold p
    BuildsAt u cold p k R → Consistent (maskP (ordered (program s) R) (byCut s k)) X →
      Fragment u cold k X ∧ ∃ Y : Execution (Event q) Nat, Lift z k cold X Y
  full : ∀ R, ∀ X : Execution (Event p) Nat,
    Builds u cold p R →
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X →
      LocalRun u cold R X ∧ Results u cold p R X ∧
      ∃ Y : Execution (Event q) Nat, Lift z n cold X Y ∧
        (FamilyAt u cold R X → FamilyAt u h.cold (steps u h.cold q) Y)

theorem transfers (main : Endpoint z) (kept : Keeps same p q)
    (cold : v.state 0 = Pair.initial B) : Transfers z n cold p q := by
  constructor
  · intro k le R X s gen ok
    have part := (Cross.record_iff u cold h.cold (Cross.shorter same le)).mp
      (Cross.records u cold h.cold kept le)
    have segment := independent gen ok
    exact ⟨segment,_,lifted main part segment⟩
  intro R X gen ok
  obtain ⟨good,fields⟩ := fromBuilds u cold p gen ok
  exact ⟨good,fields,_,liftedRun main kept gen ok⟩

/-- Necessity uses the actual field least execution. No hypothesis
that it has all the former operand edges is made. -/
theorem transfers_iff (main : Endpoint z) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (q : Posting w) :
    Transfers z n cold p q ↔ Keeps same p q := by
  refine ⟨?_,fun kept => transfers main kept cold⟩
  intro all
  obtain ⟨_,_,_,pair,_⟩ := all.full _ _ (FieldOrder.self u cold p) (canonical u cold p).1.valid
  exact (Cross.record_iff u cold h.cold same).mp (pair.original.records n (Nat.le_refl _))

theorem compatible (main : Endpoint z) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (q : Posting w) :
    Cross.Transfers z same cold p q ↔ Transfers z n cold p q := by
  rw [transfers_iff main same cold p q]
  refine ⟨?_,fun kept => Cross.transfers main kept cold⟩
  intro all
  have gen := linksGenerate u cold p
  have good := (leastRun u cold gen (linksSub u cold p)).1.valid
  obtain ⟨_,_,pair,_⟩ := all.whole _ _ gen good
  exact (Cross.record_iff u cold h.cold same).mp (pair.original.records n (Nat.le_refl _))

theorem dueTransfers_iff (main : Endpoint z) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) :
    Due p n ↔ ∃ q : Posting w, Transfers z n cold p q :=
  (Cross.due_iff same h.cold done p).trans
    (exists_congr fun q => (transfers_iff main same cold p q).symm)

theorem checkedLift_iff (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Checked v n ↔
      ∃ w m, ∃ same : Viability.PairedSame v w n, ∃ ok : Provider w m, ∃ first : First w m,
        let z := W2.Rise.model u fit ok first.1
        let a := W2.Full.Canon.cells u ok.cold m
        let x := Retag.layered fit ok first.1 a
        Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧ Retag.Relates fit ok first.1 z x ∧
          Retag.Transport z x ∧ ∀ p : Posting v, Due p n ↔
            ∃ q : Posting w, Cross.Transfers z same cold p q ∧ Transfers z n cold p q := by
  constructor
  · intro yes
    obtain ⟨w,m,same,ok,first,base,model,relation,transport,old⟩ :=
      (Cross.checkedLift_iff u fit cold n).mp yes
    refine ⟨w,m,same,ok,first,base,model,relation,transport,?_⟩
    intro p
    rw [old p]
    exact exists_congr fun q => ⟨fun t =>
      ⟨t,(compatible base.target.endpoint same cold p q).mp t⟩,And.left⟩
  rintro ⟨w,m,same,ok,first,base,model,relation,transport,_⟩
  exact (Cross.checkedGraph_iff u fit cold n).mpr
    ⟨w,m,same,ok,first,base,model,relation,transport⟩

#assert_proof_axioms transfers
#assert_proof_axioms transfers_iff
#assert_proof_axioms compatible
#assert_proof_axioms dueTransfers_iff
#assert_proof_axioms checkedLift_iff
#print axioms compatible
#print axioms dueTransfers_iff
#print axioms checkedLift_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
