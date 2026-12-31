import AMInspectEndReaders

/-! Each check, including a miss, shares its concrete writer with
a real selected reader of that same ticket. On a miss the selected
reader and inspection time must both differ. -/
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
variable {x : Checks p} {t send land close report : Nat}

structure SharedProbe (z : Supplied u fit h done) (p : Posting v)
    (rel : Event p → Event p → Prop) (X : Execution (Event p) Nat)
    (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x : Checks p) (d c : D) (s : S) (j t send land : Nat)
    (r' : R) (a : Visit v d n) : Prop where
  selected : (Y.readValue (.inr (probe a p))).testBit r'.val = true
  row : ∃ close' report', CheckRecord z p rel X F Y (probe a p)
    d c s r' j t send land a.clock.inspect close' report'
  writer : F x = (z.source.m d).writer a.row (.rdma .mask)
  rf : Y.readsFrom (.inr x) = Y.readsFrom (.inr (probe a p))
  value : Y.readValue (.inr x) = Y.readValue (.inr (probe a p))
  pair : TwoMasks z p rel F Y (probe a p) a

theorem selectedPeer (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckRecord z p rel X F Y x d c s r j t send land i close report) :
    ∃ r' a, SharedProbe z p rel X F Y x d c s j t send land r' a := by
  obtain ⟨r',on⟩ := EveningC.Reuse.nonemptyMask left.token.mask
  have high := left.actual.path.inspect.live.2.2.2
  obtain ⟨y,_,t',send',land',i',close',report',right⟩ := byReader good fixed0 binds run high r'
  obtain ⟨src,tx,rx,_,_⟩ := left.transport right
  subst t'
  subst send'
  subst land'
  have selected : (Y.readValue (.inr y)).testBit r'.val = true := by
    rw [right.mask]
    exact on
  rcases right.branch with ⟨off,_⟩|⟨_,a,names,hit,pair,_⟩
  · exact (Bool.false_ne_true (off.symm.trans selected)).elim
  subst y
  obtain ⟨same,rf,_,data⟩ := readersAgree good fixed0 binds run left.key right.key
  refine ⟨r',a,selected,⟨close',report',?_⟩,same.trans pair.1,rf,data,pair⟩
  rw [names.inspected]
  exact right

theorem skipHasPeer (good : Whole z p rel X F Y) (fixed0 : OnGraph z)
    (binds : Bound z p F) (run : Running z p rel X)
    (left : CheckRecord z p rel X F Y x d c s r j t send land i close report)
    (off : (Y.readValue (.inr x)).testBit r.val = false) :
    ∃ r' a, SharedProbe z p rel X F Y x d c s j t send land r' a ∧
      r ≠ r' ∧ x ≠ probe a p ∧ i ≠ a.clock.inspect ∧
      Native.Skips (v.channel c) d r s close j ∧ (∀ y, ¬ Decision p n x.val y) ∧
      ∀ f, Decision p n (probe a p).val (load p a.issue f) := by
  obtain ⟨r',a,peer⟩ := selectedPeer good fixed0 binds run left
  obtain ⟨_,_,right⟩ := peer.row
  have diff : r ≠ r' := by
    intro eq
    rw [eq,peer.value] at off
    exact Bool.false_ne_true (off.symm.trans peer.selected)
  obtain ⟨_,_,_,names,times⟩ := left.transport right
  rcases left.branch with ⟨_,skip,_,none⟩|⟨on,_⟩
  · exact ⟨r',a,peer,diff,fun eq => diff (names.mp eq),fun eq => diff (times.mp eq),
      skip,none,fun f => .copy a f⟩
  exact (Bool.false_ne_true (off.symm.trans on)).elim

#assert_proof_axioms selectedPeer
#assert_proof_axioms skipHasPeer
#print axioms selectedPeer
#print axioms skipHasPeer
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
