import AMAcrossRead

/-! A common mapped graph and a common posting before all original
executions. For a given full X the same Y handles every retained cut.
Independently supplied finite executions can use different Y. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut prefixAt)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
local notation "maskP" => _root_.W2.Mask.program

variable {B : Launch} {v w : Pair.Trace B} {n m k : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i : Event p} {e : z.source.g.E}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p

theorem projectsAt (le : k ≤ n) :
    Projects z cold k q i e ↔ Projects z cold n q i e ∧ byCut old k i := by
  constructor
  · rintro ⟨j,a,im⟩
    have bound := Nat.mul_le_mul_left 2 le
    exact ⟨⟨j,⟨⟨a.left.1,Nat.lt_of_lt_of_le a.left.2 bound⟩,
      ⟨a.right.1,Nat.lt_of_lt_of_le a.right.2 bound⟩,a.data⟩,im⟩,a.left⟩
  rintro ⟨⟨j,a,im⟩,on0⟩
  exact ⟨j,⟨on0,(a.stamp k).mp on0,a.data⟩,im⟩

structure GraphLift (z : Supplied u fit h done) (n : Nat) (cold : v.state 0 = Pair.initial B)
    (X : Execution (Event p) Nat) (Y : Execution (Event q) Nat) : Prop where
  original : Lift z n cold X Y
  fixed : OnGraph z
  graph : Running z q (steps u h.cold q) Y
  domain : ∀ i : Event p, (∃ e, Projects z cold n q i e) ↔
    byCut (_root_.W2.Stream.trace u.bytes cold p) n i ∧ ¬ Channel.Inspects i
  numbers : ∀ i : Event p, ∀ e, Projects z cold n q i e →
    let L := program (_root_.W2.Stream.trace u.bytes cold p)
    (L.access i = .read → X.readValue i = z.source.g.x.readValue e ∧
      Projects z cold n q (X.readsFrom i) (z.source.g.x.readsFrom e)) ∧
    (L.access i = .write → L.writeValue i = z.source.g.p.writeValue e)
  reads : ∀ k, k ≤ n → ∀ i, (prefixAt u.bytes cold p k).access i = .read →
    ReadFacts z cold n q X k i
  pairs : ∀ i j : Event p, ∀ e f, Projects z cold n q i e → Projects z cold n q j f →
    PairFacts z cold X i j e f

theorem Lift.withGraph (pair : Lift z n cold X Y) (fixed0 : OnGraph z) :
    GraphLift z n cold X Y :=
  ⟨pair,fixed0,pair.graph fixed0,pair.domain fixed0,fun _ _ a => pair.numbers a,
    fun _ le _ rd => pair.covered fixed0 le rd,fun _ _ _ _ a b => pair.pairFacts fixed0 a b⟩

structure GraphTransfers (z : Supplied u fit h done) (n : Nat)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (q : Posting w) : Prop where
  finite : ∀ k, k ≤ n → ∀ R, ∀ X : Execution (Event p) Nat,
    let s := _root_.W2.Stream.trace u.bytes cold p
    BuildsAt u cold p k R → Consistent (maskP (ordered (program s) R) (byCut s k)) X →
      Fragment u cold k X ∧ ∃ Y : Execution (Event q) Nat, GraphLift z k cold X Y
  full : ∀ R, ∀ X : Execution (Event p) Nat, Builds u cold p R →
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X →
      LocalRun u cold R X ∧ Results u cold p R X ∧
      ∃ Y : Execution (Event q) Nat, GraphLift z n cold X Y ∧
        (FamilyAt u cold R X → FamilyAt u h.cold (steps u h.cold q) Y)

theorem Transfers.withGraph (t : Transfers z n cold p q) (fixed0 : OnGraph z) :
    GraphTransfers z n cold p q := by
  constructor
  · intro k le R X s g ok
    obtain ⟨part,Y,pair⟩ := t.finite k le R X g ok
    exact ⟨part,Y,pair.withGraph fixed0⟩
  intro R X g ok
  obtain ⟨run,fields,Y,pair,time⟩ := t.full R X g ok
  exact ⟨run,fields,Y,pair.withGraph fixed0,time⟩

theorem GraphTransfers.base (t : GraphTransfers z n cold p q) : Transfers z n cold p q := by
  constructor
  · intro k le R X s g ok
    obtain ⟨part,Y,pair⟩ := t.finite k le R X g ok
    exact ⟨part,Y,pair.original⟩
  intro R X g ok
  obtain ⟨run,fields,Y,pair,time⟩ := t.full R X g ok
  exact ⟨run,fields,Y,pair.original,time⟩

theorem graphTransfers_iff (fixed0 : OnGraph z) (same : Viability.PairedSame v w n)
    (cold : v.state 0 = Pair.initial B) (p : Posting v) (q : Posting w) :
    GraphTransfers z n cold p q ↔ Cross.Keeps same p q := by
  rw [← transfers_iff fixed0.base.endpoint same cold p q]
  exact ⟨GraphTransfers.base,fun t => t.withGraph fixed0⟩

theorem checkedGraphLift_iff (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (n : Nat) :
    Checked v n ↔
      ∃ w m, ∃ same : Viability.PairedSame v w n, ∃ ok : Provider w m, ∃ first : First w m,
        let z := W2.Rise.model u fit ok first.1
        let a := W2.Full.Canon.cells u ok.cold m
        let x := Retag.layered fit ok first.1 a
        Mapped z ∧ Cross.Along z same cold ∧ ModelAt u fit ok first.1 a x ∧
          Retag.Relates fit ok first.1 z x ∧ Retag.Transport z x ∧
          ∀ p : Posting v, Cross.Due p n ↔ ∃ q : Posting w,
            Cross.Transfers z same cold p q ∧ GraphTransfers z n cold p q := by
  rw [AM.extend_iff u cold fit n]
  constructor
  · rintro ⟨w,m,same,ok,first,main,base,model,relates,transport,old0⟩
    refine ⟨w,m,same,ok,first,main,base,model,relates,transport,?_⟩
    intro p
    rw [old0 p]
    exact exists_congr fun q =>
      ⟨fun t => ⟨t.1,t.2.withGraph main.fixed⟩,fun t => ⟨t.1,t.2.base⟩⟩
  rintro ⟨w,m,same,ok,first,main,base,model,relates,transport,now0⟩
  refine ⟨w,m,same,ok,first,main,base,model,relates,transport,?_⟩
  intro p
  rw [now0 p]
  exact exists_congr fun q =>
    ⟨fun t => ⟨t.1,t.2.base⟩,fun t => ⟨t.1,t.2.withGraph main.fixed⟩⟩

#assert_proof_axioms projectsAt
#assert_proof_axioms Lift.withGraph
#assert_proof_axioms Transfers.withGraph
#assert_proof_axioms GraphTransfers.base
#assert_proof_axioms graphTransfers_iff
#assert_proof_axioms checkedGraphLift_iff
#print axioms graphTransfers_iff
#print axioms checkedGraphLift_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
