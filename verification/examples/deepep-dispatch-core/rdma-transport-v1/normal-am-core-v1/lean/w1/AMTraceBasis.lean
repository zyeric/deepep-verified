import AMBasis
import W2Stream

/-! Number writes separately within each cell. Landing writes use one
common microstep, the other four banks have their own generation keys.
Unbounded clocks and a stalled control are allowed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph
open EveningC.SerialCut (Schedule program combine)
open _root_.W2.Open (Intervals)
open _root_.W2.Stream (Bank Posting active byCut)
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000

variable {E A U V W J : Type} {s : Schedule E A} {t : Schedule U V}

/-- Only same-address writes are ranked. The numbers of two other
events may be equal or incomparable with respect to the clock. -/
def Numbered (s : Schedule E A) := ∃ gen, Increasing (program s) gen

theorem numbered_bank (b : Bank W J A) : Numbered b.ops := by
  refine ⟨Sum.elim b.gen (fun _ => 0),?_⟩
  rintro (x|i) (y|j) wx wy eq edge
  · change b.gen x < b.gen y
    change b.addr x = b.addr y at eq
    change EveningC.SerialCut.lt (b.put x) (b.put y) at edge
    rcases Nat.lt_trichotomy (b.gen x) (b.gen y) with less|same|more
    · exact less
    · have hit := b.key x y eq same
      subst y
      exact (EveningC.SerialCut.irrefl _ edge).elim
    exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans edge
      (b.rank y x eq.symm more))).elim
  all_goals contradiction

theorem numbered_pair (a : Numbered s) (b : Numbered t) :
    Numbered (combine s t) := by
  obtain ⟨left,l⟩ := a
  obtain ⟨right,r⟩ := b
  refine ⟨Sum.elim left right,?_⟩
  rintro (x|i) (y|j) wx wy eq edge
  · exact l x y wx wy (Sum.inl.inj eq) edge
  · contradiction
  · contradiction
  exact r i j wx wy (Sum.inr.inj eq) edge

theorem numbered_ranked (h : Numbered s) (ints : Intervals s) :
    Ranked (program s) := by
  obtain ⟨gen,inc⟩ := h
  refine ⟨gen,inc,?_⟩
  intro r rd
  have q := ints.spans r rd
  refine ⟨gen (s.fromWrite r)+1,?_⟩
  intro i wr eq edge
  rcases q.separated i wr eq with same | earlier | later
  · rw [same]
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (inc i _ wr q.writer (eq.trans q.alias.symm) earlier)
  exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans edge later)).elim

section Stream
variable {B : Launch} {v : Pair.Trace B} (a : ∀ d, Direct.Bytes B d)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)

theorem numbered_joint (v : Pair.Trace B) : Numbered (_root_.W2.Open.Joint.both v a) := by
  let z := _root_.W2.Open.Joint.both v a
  have micro (i : _root_.W2.Open.Joint.Index) (wi : z.access i = .write) :
      (z.time i).2 = 1 := by
    obtain ⟨d,e⟩ := i
    change _root_.W2.Open.Landing.access v d e = .write at wi
    change (_root_.W2.Open.Landing.mark v d e).2 = 1
    cases e with
    | put c src q f =>
      by_cases yes : _root_.W2.Open.Landing.Ever v d c src q
      · obtain ⟨_,_,_,pack⟩ := yes
        rw [_root_.W2.Open.Landing.marked pack]
      rw [_root_.W2.Open.Landing.access,ite_eq_right yes] at wi
      contradiction
    | get =>
      rw [_root_.W2.Open.Landing.access] at wi
      split at wi <;> contradiction
    | port => contradiction
  refine ⟨fun i => (z.time i).1,?_⟩
  intro i j wi wj _ edge
  change EveningC.SerialCut.lt (z.time i) (z.time j) at edge
  rcases edge with early | ⟨_,less⟩
  · exact early
  rw [micro i wi,micro j wj] at less
  exact (Nat.lt_irrefl _ less).elim

theorem trace_ranked : Ranked (program (_root_.W2.Stream.trace a cold p)) := by
  have numerals := numbered_pair (numbered_joint a v)
    (numbered_pair (numbered_bank (_root_.W2.Stream.buffer a v))
      (numbered_pair (numbered_bank (_root_.W2.Stream.peers a cold p))
        (numbered_pair (numbered_bank (_root_.W2.Stream.tiles a v))
          (numbered_bank (_root_.W2.Stream.outputs a v)))))
  exact numbered_ranked numerals (_root_.W2.Stream.spans a cold p)
end Stream

theorem left_active {i j : E} (edge : localOrder (program s) i j) :
    active s i := by
  rcases edge.2.2 with ⟨wr,_⟩ | ⟨rd,_⟩
  · change s.access i = .write at wr
    unfold active
    rw [wr]
    decide
  change s.access i = .read at rd
  unfold active
  rw [rd]
  decide

theorem basis_active (s : Schedule E A) :
    restricted (basis (program s)) (active s) =
      basis (_root_.W2.Mask.program (program s) (active s)) :=
  basis_mask _ _ (fun _ _ _ _ _ _ kj => left_active kj)

theorem basis_cut (s : Schedule E A) (k : Nat) :
    restricted (basis (program s)) (byCut s k) =
      basis (_root_.W2.Mask.program (program s) (byCut s k)) := by
  apply basis_mask
  intro i w j _ live _ wj
  refine ⟨left_active wj,?_⟩
  have edge := wj.1
  change EveningC.SerialCut.lt (s.time w) (s.time j) at edge
  rcases edge with early | ⟨same,_⟩
  · exact Nat.lt_trans early live.2
  rw [same]
  exact live.2

theorem active_same (s : Schedule E A) (rank : Ranked (program s)) (X : Execution E Nat) :
    Consistent (_root_.W2.Mask.program (ordered (program s) (basis (program s))) (active s)) X ↔
    Consistent (_root_.W2.Mask.program (ordered (program s) (localOrder (program s))) (active s)) X := by
  rw [ordered_mask,ordered_mask,basis_active,local_mask]
  exact basis_same ((Clocked.serial s).mask _) (rank.mask _) X

theorem cut_same (s : Schedule E A) (k : Nat) (rank : Ranked (program s)) (X : Execution E Nat) :
    Consistent (_root_.W2.Mask.program (ordered (program s) (basis (program s))) (byCut s k)) X ↔
    Consistent (_root_.W2.Mask.program (ordered (program s) (localOrder (program s))) (byCut s k)) X := by
  rw [ordered_mask,ordered_mask,basis_cut,local_mask]
  exact basis_same ((Clocked.serial s).mask _) (rank.mask _) X

#assert_proof_axioms active_same
#assert_proof_axioms cut_same
#assert_proof_axioms numbered_bank
#assert_proof_axioms numbered_pair
#assert_proof_axioms numbered_ranked
#assert_proof_axioms numbered_joint
#assert_proof_axioms trace_ranked
#assert_proof_axioms left_active
#assert_proof_axioms basis_active
#assert_proof_axioms basis_cut
#print axioms trace_ranked
end Q1.Progress.Output.Dispatch.Late.Night.AM
