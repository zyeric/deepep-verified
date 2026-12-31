import ParamPrefix
import DispatchGate
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch
namespace Q
variable {q : Q}
def entry (q : Q) : Nat → Nat
  | 0 => 0
  | i+1 => if q.stop i = i+1 then i+1 else entry q i

theorem past (q : Q) (i : Nat) : q.entry i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [entry];split <;> omega

def r69 (j : q.I) := q.batch j - q.entry j.val
def r70 (j : q.I) := j.val - q.entry j.val + 1
def done (j : q.I) := r69 j ≤ r70 j
instance (j : q.I) : Decidable (done j) := by unfold done;infer_instance

theorem Valid.branchAt (h : q.Valid) (j : q.I) : done j ↔ j.val+1 = q.batch j := by
  have := (h.partition j).1
  have := q.past j
  unfold done r69 r70
  omega

theorem Valid.next (h : q.Valid) (i j : q.I) (eq : i.val+1 = j.val) :
    (if done i then q.entry j.val = j.val ∧ q.batch i = j.val
     else q.entry j.val = q.entry i.val ∧ q.batch j = q.batch i) := by
  have e : q.entry j.val = if q.batch i = j.val then j.val else q.entry i.val := by
    rw [← eq,entry];rfl
  split
  next z => rw [e,ite_eq_left ((h.branchAt i).mp z |>.symm.trans eq)];exact ⟨rfl,((h.branchAt i).mp z).symm.trans eq⟩
  next z =>
    have := mt (h.branchAt i).mpr z
    obtain ⟨lo,_,_,same,_⟩ := h.partition i
    rw [e,ite_eq_right (by omega)]
    exact ⟨rfl,by unfold batch;rw [← eq];exact same (by omega)⟩

def refund (q : Q) (j : q.I) :=
  if done j then (if q.n-(j.val+1) = 0 then 9 else 10) else 0

-- Per-PC predicates, including the remaining-count branch taken only by lane 0.
def active (p : Prefix) (j : q.I) (l : Lane) : Cmd → Prop
  | .header => True
  | .putMeta | .takeX | .putX => (full-1).testBit l.val = false
  | .index | .weight | .putId | .putWt => (full-15).testBit l.val = false
  | .credit => (if done j then full else 0).testBit l.val = true ∧
      (full-1).testBit l.val = false ∧ p.r0 l.val-(j.val+1) ≠ 0
  | .last => (if done j then full else 0).testBit l.val = true ∧
      (full-1).testBit l.val = false ∧ p.r0 l.val-(j.val+1) = 0

def needed (j : q.I) (l : Lane) : Cmd → Prop
  | .header => True
  | .putMeta | .takeX | .putX => l.val=0
  | .index | .weight | .putId | .putWt => l.val<4
  | .credit => l.val=0 ∧ j.val+1=q.batch j ∧ q.batch j<q.n
  | .last => l.val=0 ∧ j.val+1=q.batch j ∧ q.batch j=q.n

theorem Valid.gate {p : Prefix} (h : q.Valid) (hp : p.matchesQ q)
    (j : q.I) (l : Lane) (c : Cmd) : active p j l c ↔ needed j l c := by
  obtain ⟨f,g,t⟩ := masks l
  cases c <;> simp [active,needed,g,t,p.remaining hp h]
  all_goals
    by_cases e : done j
    · have := (h.branchAt j).mp e
      simp [e,f] <;> omega
    · have := mt (h.branchAt j).mpr e
      simp [e] <;> omega

theorem Valid.refundAt (h : q.Valid) (j : q.I) :
    (q.refund j = 10 ↔ needed j 0 .credit) ∧ (q.refund j = 9 ↔ needed j 0 .last) ∧
    (q.refund j = 0 ↔ j.val+1 ≠ q.batch j) := by
  simp only [refund,needed,h.branchAt]
  change (_ ↔ 0=0 ∧ _) ∧ (_ ↔ 0=0 ∧ _) ∧ _
  split <;> first | split <;> omega | omega

theorem Valid.once (h : q.Valid) (a : q.End) :
    ∃ j : q.I, h.endpoint j = a ∧ q.refund j ≠ 0 ∧
      ∀ i : q.I, h.endpoint i = a → q.refund i ≠ 0 → i=j := by
  obtain ⟨j,fin,eq⟩ := Valid.terminal a
  refine ⟨j,Subtype.ext fin,fun z => ((h.refundAt j).2.2.mp z) (eq.trans fin.symm),?_⟩
  intro i e z
  have ef : q.batch i = a.val := congrArg Subtype.val e
  have := (h.refundAt i).2.2
  exact Fin.ext (by omega)
#assert_proof_axioms Valid.once
#assert_proof_axioms Valid.gate
end Q
end CommVerify.DeepEP.Normal
