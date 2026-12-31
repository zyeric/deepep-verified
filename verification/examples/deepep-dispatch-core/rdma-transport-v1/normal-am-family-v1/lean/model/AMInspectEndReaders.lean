import AMInspectEndKey

/-! The RF equivalence classes of checks forget only the reader.
This is equality of actual writers, even for equal-valued masks.
Distinct readers share transport but have distinct check ticks. -/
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
open EveningC.Reuse.Projection (Op)
variable {x y : Checks p} {d' c' : D} {s' : S} {r' : R} {j' : Nat}

theorem checkWriter_iff (fixed0 : OnGraph z) (binds : Bound z p F)
    (left : CheckKey x d c s r j) (right : CheckKey y d' c' s' r' j') :
    F x = F y ↔ d = d' ∧ c = c' ∧ s = s' ∧ j = j' := by
  obtain ⟨i,_,a⟩ := left
  obtain ⟨k,_,b⟩ := right
  refine ((fixed0.images p).exactPair _ _ _ _ (binds x) (binds y)).symm.trans ?_
  rw [a,b]
  change ((Sum.inl (d,Op.put c s j .mask) : Event p) = Sum.inl (d',Op.put c' s' j' .mask)) ↔ _
  constructor
  · intro eq
    have name : (d,Op.put c s j .mask) = (d',Op.put c' s' j' .mask) := Sum.inl.inj eq
    obtain ⟨dest,rest⟩ := Prod.mk.inj name
    obtain ⟨ch,src,num,_⟩ := Op.put.inj rest
    exact ⟨dest,ch,src,num⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rfl

theorem checkRF_iff (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d' c' s' r' j') :
    Y.readsFrom (.inr x) = Y.readsFrom (.inr y) ↔ d = d' ∧ c = c' ∧ s = s' ∧ j = j' := by
  rw [(checkRead good fixed0 binds run x).source,(checkRead good fixed0 binds run y).source]
  exact Iff.trans ⟨Sum.inl.inj,congrArg Sum.inl⟩ (checkWriter_iff fixed0 binds left right)

theorem readersAgree (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckKey x d c s r j) (right : CheckKey y d c s r' j) :
    F x = F y ∧ Y.readsFrom (.inr x) = Y.readsFrom (.inr y) ∧
      X.readValue x.val = X.readValue y.val ∧ Y.readValue (.inr x) = Y.readValue (.inr y) := by
  have same := (checkWriter_iff fixed0 binds left right).mpr ⟨rfl,rfl,rfl,rfl⟩
  have first := checkRead good fixed0 binds run x
  have last := checkRead good fixed0 binds run y
  rw [same] at first
  have eq := first.stored.symm.trans last.stored
  exact ⟨same,first.source.trans last.source.symm,eq,first.loaded.trans (eq.trans last.loaded.symm)⟩

theorem CheckRecord.transport {t send land close report t' send' land' i' close' report' : Nat}
    (left : CheckRecord z p rel X F Y x d c s r j t send land i close report)
    (right : CheckRecord z p rel X F Y y d c s r' j t' send' land' i' close' report') :
    t = t' ∧ send = send' ∧ land = land' ∧ (x = y ↔ r = r') ∧ (i = i' ↔ r = r') := by
  have a : Access (v.channel c) d s r j .metadata i := .inspect left.logged
  have b : Access (v.channel c) d s r' j .metadata i' := .inspect right.logged
  obtain ⟨tx,rx⟩ := Native.Joint.sameTransport left.actual.path right.actual.path
  refine ⟨(left.token.same right.token rfl rfl).2,tx,rx,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro eq
    subst y
    exact (left.key.names right.key).2.2.2.1
  · intro eq
    subst r'
    exact left.key.only right.key
  · intro eq
    rw [eq] at a
    exact (a.sameTick b).1
  intro eq
  rw [eq] at a
  exact a.unique b

#assert_proof_axioms checkWriter_iff
#assert_proof_axioms checkRF_iff
#assert_proof_axioms readersAgree
#assert_proof_axioms CheckRecord.transport
#print axioms checkRF_iff
#print axioms CheckRecord.transport
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
