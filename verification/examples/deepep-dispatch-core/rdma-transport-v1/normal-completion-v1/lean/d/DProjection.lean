import DProviders
import DControl
import DHeader

/-! Consume B's projection without replacing the walks, reports,
accepted tapes, clock or receiver intervals. The abstract interface
does not specify ring parameters or the split outside valid tokens,
so record those representational facts separately. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {a : Direct.Bytes B d}

abbrev Provided (v : Pair.Trace B) (n : Nat) (a : Direct.Bytes B d) :=
  Output.Evening.Projection v n d (payload a)

namespace Provided
variable (z : Provided v n a)

def Rings :=
  ∀ c, (z.plan.chan c).capacity = 4 ∧ (z.plan.chan c).chunk = 2 ∧
    ∀ r, (z.plan.q c r).capacity = 4

theorem layout : DLayout.Channels B d z.plan.chan :=
  Header.canonical (z.aligned 0).input

theorem stamps (c : D) : Stamped v n d c (z.plan.chan c) := by
  intro s q lt
  have size : q < (z.plan.chan c).n s := by
    rw [Chain.Channel.n,(layout z).streams,Port.count]
    exact lt
  exact z.packet c s ⟨q,size⟩

theorem stops (c : D) (r : R) (i j : Nat) (hi : i < n)
    (step : Extra.Fifo.Cross (taken (v.channel c) d r) i j) :
    (z.plan.q c r).stop j = taken (v.channel c) d r (i+1) := by
  have lt : j < (z.plan.q c r).n := by
    rw [← (z.aligned r).bound c]
    exact Nat.lt_of_lt_of_le step.2 (takenMono _ _ _ _ _ hi)
  obtain ⟨e,k,_,m,line,_,_,_,_,_,stop⟩ := z.anchored c r ⟨j,lt⟩
  have endAt := line.path.finish
  have hc : e.point.channel = c := m.1
  have hj : e.point.index = j := m.2.1
  rw [hc,hj] at endAt
  have same := Extra.Fifo.once (takenMono _ _ _) endAt step
  rw [same] at stop
  exact stop

theorem ledger (ring : Rings z) : Ledger v n d z.plan.chan :=
  ⟨layout z,fun c r => (z.aligned r).visits c,ring,stamps z,
    fun c s => ⟨z.tape c s,z.accepted c s⟩,stops z⟩

theorem anchor {r : R} {e : Item} {t : Clocks} {j : z.plan.Event r}
    (l : Line v d r n e t) (m : Bridge.Matches B d e z.plan r j) :
    (∀ b, (z.clock j.1).atHit r j.2 b = t.copy) ∧
    (z.clock j.1).last r j.2 = t.copy ∧ (z.clock j.1).done r j.2 = t.wait := by
  obtain ⟨f,k,act,matched,ln,_,atCopy,last,wait,_⟩ := z.anchored j.1 r j.2
  have point : f.point = e.point := by
    change Point.mk f.point.channel f.point.index = Point.mk e.point.channel e.point.index
    rw [matched.1,m.1,matched.2.1,m.2.1]
  have id := act.byPoint l.observed point
  subst f
  have eq := ln.unique l
  subst k
  exact ⟨atCopy,last,wait⟩

theorem packed :
    z.plan.pad = (DLayout.plan a (layout z)).pad := by
  rw [z.pad]
  funext c s i
  change a.pad s (Chain.get (Bridge.packets B d c) s i).token =
    a.pad s (Chain.get (z.plan.chan c).p s i).token
  rw [(layout z).streams]

private theorem extPlan {p q : Safe.Plan} (n : p.n = q.n) (cut : p.cut = q.cut)
    (src : p.src = q.src) (lo : p.lo = q.lo) (experts : p.experts = q.experts)
    (pad : p.pad = q.pad) (chan : p.chan = q.chan) : p = q := by
  cases p
  cases q
  simp only at n cut src lo experts pad chan
  subst_vars
  rfl

theorem samePlan (split : z.plan.cut = B.cut) :
    z.plan = DLayout.plan a (layout z) :=
  extPlan (funext (z.aligned 0).input.lengths) split z.src z.lo z.experts (packed z) rfl

#assert_proof_axioms ledger
#assert_proof_axioms anchor
#assert_proof_axioms samePlan
#print axioms ledger
#print axioms samePlan
end Provided
end Q1.Progress.Output.Dispatch
