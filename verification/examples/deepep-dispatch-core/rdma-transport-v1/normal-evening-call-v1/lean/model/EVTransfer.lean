import EVTouch
import AMSuffixShorter

/-! From a GraphLift to a fixed augmented graph, at every smaller cut.
The same T carries SamePrefix at all these cuts. Requiring the entire
GraphLift at every cut has the extra InOrder condition. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v w : Pair.Trace B} {m n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider w m} {done : w.Finished m} {z : Supplied u fit h done}
    {cold : v.state 0 = Pair.initial B} {p : Posting v} {q a : Posting w}
    {H : Checks a → z.source.g.E} {Y : Execution (Carrier z a) Nat}
    {X : Execution (Event p) Nat} {T : Execution (Event q) Nat}
    {i j : Event p} {e f : Carrier z a}

local notation "src0" => _root_.W2.Stream.trace u.bytes cold p
local notation "dst0" => _root_.W2.Stream.trace u.bytes h.cold q
local notation "graph0" => added z a (Join.guarded u h.cold a m) H
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

structure Linked (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat)
    (n : Nat) (cold : v.state 0 = Pair.initial B)
    {p : Posting v} {q : Posting w} (X : Execution (Event p) Nat)
    (T : Execution (Event q) Nat) : Prop extends GraphLift z n cold X T where
  receiver : Join.View z a H Y q (steps u h.cold q) T
  prefixViews : ∀ k, k ≤ n →
    Cross.SamePrefix u cold h.cold k X T ∧ Observes z a H Y cold k X
  calendarTest : (∀ k, k ≤ n → GraphLift z k cold X T) ↔ Cross.InOrder u cold n X

theorem link (g : Join.Recorded z a H Y) (lift : GraphLift z n cold X T) :
    Linked z a H Y n cold X T := by
  have ok := lift.original.run.valid
  have view0 := g.every q _ T (FieldOrder.self u h.cold q) ok
  refine ⟨lift,view0,?_,Suffix.acrossCuts lift⟩
  intro k le
  have slice := Suffix.shorten le lift.original.original ok
  exact ⟨slice,observe slice view0⟩

/-- Once z, a, H, Y, q are fixed, an arbitrary admissible finite or full
source X uses a single receiver T for all of its shorter observations.
T may depend on X. The least pair is also delivered independently. -/
structure Coupled (z : Supplied u fit h done) (a : Posting w)
    (H : Checks a → z.source.g.E) (Y : Execution (Carrier z a) Nat)
    (n : Nat) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (q : Posting w) : Prop extends Handoff z n cold p q where
  chosen :
    let L := least (_root_.W2.Stream.trace u.bytes cold p) (steps u cold p)
    let T := least (_root_.W2.Stream.trace u.bytes h.cold q) (steps u h.cold q)
    ∀ k, k ≤ n → Linked z a H Y k cold L T
  fragment : ∀ k, k ≤ n → ∀ R, ∀ X : Execution (Event p) Nat,
    let s := _root_.W2.Stream.trace u.bytes cold p
    BuildsAt u cold p k R → Consistent (maskP (ordered (program s) R) (byCut s k)) X →
      Fragment u cold k X ∧ ∃ T : Execution (Event q) Nat, Linked z a H Y k cold X T
  complete : ∀ R, ∀ X : Execution (Event p) Nat,
    Builds u cold p R →
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes cold p)) R) X →
      LocalRun u cold R X ∧ Results u cold p R X ∧
      ∃ T : Execution (Event q) Nat, Linked z a H Y n cold X T ∧
        (FamilyAt u cold R X → FamilyAt u h.cold (steps u h.cold q) T)

theorem couple (g : Join.Recorded z a H Y) (tr : GraphTransfers z n cold p q) :
    Coupled z a H Y n cold p q := by
  have d := handoff tr
  refine ⟨d,fun _ le => link g (d.both.1 _ le),?_,?_⟩
  · intro k le R X s build ok
    obtain ⟨part,T,lift⟩ := tr.finite k le R X build ok
    exact ⟨part,T,link g lift⟩
  intro R X build ok
  obtain ⟨run0,fields,T,lift,clock⟩ := tr.full R X build ok
  exact ⟨run0,fields,T,link g lift,clock⟩

theorem coupled_iff (fixed0 : OnGraph z) (g : Join.Recorded z a H Y)
    (same : Viability.PairedSame v w n) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (q : Posting w) :
    Coupled z a H Y n cold p q ↔ Cross.Keeps same p q := by
  rw [← graphTransfers_iff fixed0 same cold p q]
  exact ⟨fun t => t.toHandoff.toGraphTransfers,couple g⟩

theorem transfer_iff (fixed0 : OnGraph z) (g : Join.Recorded z a H Y)
    (same : Viability.PairedSame v w n) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) :
    Cross.Due p n ↔ ∃ q : Posting w,
      Cross.Transfers z same cold p q ∧ Coupled z a H Y n cold p q := by
  rw [Cross.due_iff same h.cold done p]
  apply exists_congr
  intro q
  have equiv := coupled_iff fixed0 g same cold p q
  exact ⟨fun paid => ⟨Cross.transfers fixed0.base.endpoint paid cold,equiv.mpr paid⟩,
    fun t => equiv.mp t.2⟩

theorem retains (same : Viability.PairedSame v v n) (p : Posting v) :
    Cross.Includes same p p := by
  intro i sent early
  exact ⟨sent,rfl⟩

theorem own (fixed0 : OnGraph z) (g : Join.Recorded z a H Y)
    (n : Nat) (p : Posting w) : Coupled z a H Y n h.cold p p := by
  have same : Viability.PairedSame w w n := ⟨rfl,fun _ _ => rfl⟩
  exact (coupled_iff fixed0 g same h.cold p p).mpr
    ⟨retains same p,retains (_root_.W2.Stream.reverse same) p⟩

#assert_proof_axioms link
#assert_proof_axioms couple
#assert_proof_axioms coupled_iff
#assert_proof_axioms transfer_iff
#assert_proof_axioms retains
#assert_proof_axioms own
#print axioms transfer_iff
#print axioms own
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
