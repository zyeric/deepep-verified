import AMInspectEndTwice
import AMInspectEndControls

/-! Enter through an arbitrary check of an arbitrary joined execution.
Recover its actual reader, source, mask, decision and report. A miss
has no copy or decision edge. For a hit, all and only the loads of
the recovered visit are decision targets. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open EveningC.Reuse (Access)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {d c : D} {s : S} {r : R} {j i : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v}
open CommVerify.EventGraph (Execution)
open EveningC (Read)
open Native.Joint (Token Readout)
variable {rel : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
local notation "G" => added z p rel F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
open _root_.W2.Stream (load)

structure CheckRecord (z : Supplied u fit h done) (p : Posting v)
    (rel : Event p → Event p → Prop) (X : Execution (Event p) Nat)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) (x : Checks p)
    (d c : D) (s : S) (r : R) (j t send land i close report : Nat) : Prop where
  named : x.val = checkMask p d c s r j i
  token : Token B c d s t j
  actual : Readout (v.channel c) d s r j n send land i close report
  logged : (v.channel c).event d r i = some (.inspect s j (j%4) (Y.readValue (.inr x)))
  origin : X.readsFrom x.val = .inl (d,.put c s j .mask)
  same : Y.readValue (.inr x) = X.readValue x.val
  mask : Y.readValue (.inr x) = (B.mask s d ((B.slice c).first s+t)).val
  tested : (Y.readValue (.inr x)).testBit r.val = ((B.slice c).cfg d r).routed s j
  joined : Read (added z p rel F) Y (.inr x) (.inl (F x)) (Y.readValue (.inr x))
  cuts : ∀ k, Read (maskP (added z p rel F) (Live z p k)) (maskX Y (Live z p k))
    (.inr x) (.inl (F x)) (Y.readValue (.inr x)) ↔ i < k
  branch :
    ((Y.readValue (.inr x)).testBit r.val = false ∧ Native.Skips (v.channel c) d r s close j ∧
      NoCopy v d c s r j i ∧ ∀ y, ¬ Decision p n x.val y) ∨
    ((Y.readValue (.inr x)).testBit r.val = true ∧ ∃ a : Visit v d n,
      SameControls a c s r j t send land i close ∧ probe a p = x ∧
      TwoMasks z p rel F Y x a ∧ ∀ y, Decision p n x.val y ↔ ∃ f, y = load p a.issue f)

theorem everyCheck (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X) (x : Checks p) :
    ∃ d c s r j t send land i close report,
      CheckRecord z p rel X F Y x d c s r j t send land i close report := by
  obtain ⟨d,c,s,r,j,i,act,eq⟩ := x.property
  obtain ⟨t,send,land,close,report,tok,row⟩ := inspectionRow h.cold done act
  have rawRead := maskWord run.exactRun.full act tok
  have log0 := maskControl run.exactRun.full done act
  have first := checkRead good fixed0 binds run x
  have val := first.loaded.trans (congrArg X.readValue eq)
  have logged0 : (v.channel c).event d r i = some (.inspect s j (j%4) (Y.readValue (.inr x))) := by
    rw [val]
    exact log0.1
  have test : (Y.readValue (.inr x)).testBit r.val = ((B.slice c).cfg d r).routed s j := by
    rw [val]
    exact log0.2.1
  have src := (congrArg X.readsFrom eq).trans rawRead.source
  have rd : Read G Y (.inr x) (.inl (F x)) (Y.readValue (.inr x)) := by
    rw [first.loaded]
    exact first
  refine ⟨d,c,s,r,j,t,send,land,i,close,report,eq,tok,row,logged0,src,first.loaded,
    val.trans rawRead.loaded,test,rd,?_,?_⟩
  · intro k
    refine (retained_iff (good.restriction k) rd).trans ((checked Issue.start x k).trans ?_)
    rw [eq]
    exact checkTime (p := p) u h.cold Issue.start act k
  rcases choiceAtRow row with ⟨off,skip,none⟩|⟨on,_⟩
  · refine .inl ⟨test.trans off,skip,none,?_⟩
    rw [eq]
    exact (noDecisionBit run.exactRun.full done act).mp (log0.2.1.trans off)
  obtain ⟨a,id⟩ := visitOfTaken h.cold ((selectedAtRow h.cold done act).mp on)
  have hit : probe a p = x := Subtype.ext (((identifiedProbe p act a).mp id).trans eq.symm)
  have pair := readTwice good fixed0 binds run a
  rw [hit] at pair
  refine .inr ⟨test.trans on,a,controlsOfVisit tok row id,hit,pair,?_⟩
  intro y
  rw [eq]
  refine (decisionAt (p := p) (n := n) act y).trans ?_
  constructor
  · rintro ⟨b,who,rest⟩
    have same := visitOfIdentity who id
    subst b
    exact rest
  exact fun rest => ⟨a,id,rest⟩

#assert_proof_axioms everyCheck
#print axioms everyCheck
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
