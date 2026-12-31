import AMOpenRecover
import AMOpenSlice

/-! Rank-preserving active correspondence. The raw serial clock,
access, address and stored value agree. Every selected cross-address
dependency is preserved, regardless of the original program order. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Event Posting Fact label uniqueLabel byCut active pull fill load
  deposit take store stage fetch emit reverse)
open EveningC.SerialCut (program prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 15500000
variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i i' : Event p} {j j' : Event q}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes init q

namespace Match
variable (a : Match u cold init n i j) (b : Match u cold init n i' j')
include a

theorem name : label p i = label q j := congrArg Fact.name a.data
theorem access : (old).access i = (new).access j := congrArg Fact.access a.data
theorem location : (old).addr i = (new).addr j := congrArg Fact.addr a.data
theorem payload : (old).value i = (new).value j := congrArg Fact.value a.data
theorem clock : (old).time i = (new).time j := congrArg Fact.time a.data
theorem rank : AM.stamp old i = AM.stamp new j := by unfold AM.stamp; rw [a.clock]

include b

theorem alias : ((old).addr i = (old).addr i') ↔ ((new).addr j = (new).addr j') := by
  rw [a.location,b.location]

theorem earlier : prior old i i' ↔ prior new j j' := by
  unfold prior
  rw [a.clock,b.clock]

theorem order : localOrder (program old) i i' ↔ localOrder (program new) j j' := by
  simp only [localOrder,conflict,program,prior,a.clock,b.clock,a.access,b.access,
    a.location,b.location]

theorem dependency {same : Viability.PairedSame v w n}
    (paid : Includes same p q) (edge : Depends p i i') : Depends q j j' := by
  cases edge with
  | input x f =>
    have tick := b.left.2
    change 2*x.start < 2*n at tick
    let y := x.across same (by omega)
    have l : j = load q y f := uniqueLabel q _ _ a.name.symm
    have r : j' = fill q y f := uniqueLabel q _ _ b.name.symm
    rw [l,r]
    exact .input y f
  | post x f =>
    have tick := b.left.2
    change 2*p.tick x.val < 2*n at tick
    have early : p.tick x.val < n := by omega
    let y : q.Written := ⟨x.val.across same
      (Nat.lt_of_le_of_lt (p.lower x.val x.property) early),(paid x.val x.property early).1⟩
    have l : j = pull q y.val f := uniqueLabel q _ _ a.name.symm
    have r : j' = deposit q y f := uniqueLabel q _ _ b.name.symm
    rw [l,r]
    exact .post y f
  | save e x =>
    have tick := b.left.2
    change 2*e.last < 2*n at tick
    let y := e.across same cold (by omega)
    have l : j = take q y (.x x) := uniqueLabel q _ _ a.name.symm
    have r : j' = store q y x := uniqueLabel q _ _ b.name.symm
    rw [l,r]
    exact .save y x
  | arg e x f =>
    have tick := b.left.2
    change 2*e.last < 2*n at tick
    let y := e.across same cold (by omega)
    have l : j = stage q y x := uniqueLabel q _ _ a.name.symm
    have r : j' = emit q y f := uniqueLabel q _ _ b.name.symm
    rw [l,r]
    exact .arg y x f
  | operand e op f =>
    have tick := b.left.2
    change 2*e.last < 2*n at tick
    let y := e.across same cold (by omega)
    have l : j = take q y op := uniqueLabel q _ _ a.name.symm
    have r : j' = emit q y f := uniqueLabel q _ _ b.name.symm
    rw [l,r]
    exact .operand y op f

theorem required {other : Viability.PairedSame w v n}
    (paid : Includes other q p) (slice : Slice u cold n R X)
    (edge : flow u init q j j') : X.cause i i' := by
  rcases edge with conflict0|dep
  · apply slice.cover
    unfold _root_.W2.Stream.prefixAt
    rw [← local_mask]
    exact ⟨a.left,b.left,(a.order b).mpr conflict0⟩
  exact slice.depends i i' (a.swap.dependency b.swap paid dep) b.left
end Match

theorem activeFlow (edge : flow u init q j j') : active new j ∧ active new j' := by
  rcases edge with ⟨_,_,pair⟩|dep
  · change (new).access j ≠ .other ∧ (new).access j' ≠ .other
    rcases pair with ⟨wr,rd|wr'⟩|⟨rd,wr⟩
    · change (new).access j = .write at wr
      change (new).access j' = .read at rd
      rw [wr,rd]
      decide
    · change (new).access j = .write at wr
      change (new).access j' = .write at wr'
      rw [wr,wr']
      decide
    change (new).access j = .read at rd
    change (new).access j' = .write at wr
    rw [rd,wr]
    decide
  have both := depActive u init q dep
  exact ⟨both.1,both.2.1⟩

#assert_proof_axioms Match.name
#assert_proof_axioms Match.access
#assert_proof_axioms Match.location
#assert_proof_axioms Match.payload
#assert_proof_axioms Match.clock
#assert_proof_axioms Match.rank
#assert_proof_axioms Match.alias
#assert_proof_axioms Match.earlier
#assert_proof_axioms Match.order
#assert_proof_axioms Match.dependency
#assert_proof_axioms Match.required
#assert_proof_axioms activeFlow
#print axioms Match.required
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
