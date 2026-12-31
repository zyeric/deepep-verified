import ParamRoute
import CommVerify.EventGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

structure Q extends Route where
  capacity : Nat
  stop : Nat → Nat
  tails : List Nat

namespace Q
variable (q : Q)
abbrev I := Fin q.n
abbrev Scan := Fin q.tails.length
def top (k : q.Scan) := q.tails[k.val]
def batch (j : q.I) := q.stop j.val
def paid (a : Nat) := 0 < a ∧ a ≤ q.n ∧ q.stop (a-1) = a
instance (a : Nat) : Decidable (q.paid a) := by unfold paid;infer_instance
abbrev End := {a : Nat // q.paid a}
abbrev Wrap := {j : q.I // q.capacity ≤ j.val}
def pick (a : Nat) := q.tails.idxOf a

-- The upper boundary is constant throughout each half-open receive batch.
def bounds (j : q.I) :=
  let u := q.batch j
  j.val < u ∧ u ≤ q.n ∧ u ≤ j.val+q.capacity ∧
    (j.val+1 < u → q.stop (j.val+1) = u) ∧ u ∈ q.tails

instance (j : q.I) : Decidable (q.bounds j) := by unfold bounds;dsimp only;infer_instance

structure Valid : Prop where
  route : q.toRoute.Valid
  positive : 0 < q.capacity
  partition : ∀ j, q.bounds j
  ordered : q.tails.Pairwise (· ≤ ·)
  finite : ∀ k : q.Scan, q.top k ≤ q.n

theorem distance {a b c : Nat} (_pos : 0 < c) (lt : a < b)
    (slot : a%c = b%c) : a+c ≤ b := by
  have x := Nat.mod_add_div a c
  have y := Nat.mod_add_div b c
  have p := Nat.div_le_div_right (c:=c) (Nat.le_of_lt lt)
  have inc : a/c+1 ≤ b/c := by
    by_cases eq : a/c = b/c
    · rw [eq] at x;omega
    omega
  have k := Nat.mul_le_mul_left c inc
  rw [Nat.mul_add,Nat.mul_one] at k
  omega

namespace Valid
variable {q} (h : q.Valid)
include h

theorem inside (j : q.I) (a : Nat) (lo : j.val ≤ a) (hi : a < q.batch j) :
    q.stop a = q.batch j := by
  induction a with
  | zero => rw [show 0 = j.val by omega];rfl
  | succ a ih =>
    by_cases eq : a+1=j.val
    · rw [eq];rfl
    have e := ih (by omega) (by omega)
    have n := (h.partition j).2.1
    let i : q.I := ⟨a,by omega⟩
    have same : q.batch i = q.batch j := e
    exact ((h.partition i).2.2.2.1 (by rw [same];exact hi)).trans same

theorem closed (j : q.I) : q.paid (q.batch j) := by
  have ⟨lo,hi,_⟩ := h.partition j
  exact ⟨by omega,hi,h.inside j _ (by omega) (by omega)⟩

theorem nondecreasing {i j : q.I} (lt : i.val ≤ j.val) : q.batch i ≤ q.batch j := by
  by_cases hi : j.val < q.batch i
  · exact Nat.le_of_eq (h.inside _ _ lt hi).symm
  have := (h.partition j).1
  omega

theorem before {i : q.I} (a : q.End) (le : i.val < a.val) : q.batch i ≤ a.val := by
  by_cases hi : a.val ≤ q.batch i
  · have eq := h.inside i (a.val-1) (by omega) (by omega)
    rw [a.property.2.2] at eq;omega
  omega

theorem offer (a : q.End) : a.val ∈ q.tails := by
  have ⟨pos,le,eq⟩ := a.property
  have v := (h.partition ⟨a.val-1,by omega⟩).2.2.2.2
  change q.stop (a.val-1) ∈ q.tails at v
  rwa [eq] at v

def select (h : q.Valid) (a : q.End) : q.Scan := ⟨q.pick a.val,List.idxOf_lt_length_of_mem (h.offer a)⟩

theorem chosen (a : q.End) : q.top (h.select a) = a.val :=
  List.getElem_idxOf (h.select a).isLt

def endpoint (h : q.Valid) (j : q.I) : q.End := ⟨_,h.closed j⟩
def grant (h : q.Valid) (k : q.Wrap) : q.End :=
  h.endpoint ⟨k.val.val-q.capacity,by have := k.val.isLt;omega⟩

theorem room (k : q.Wrap) : (h.grant k).val ≤ k.val.val ∧
    k.val.val < (h.grant k).val+q.capacity := by
  let i : q.I := ⟨k.val.val-q.capacity,by have := k.val.isLt;omega⟩
  obtain ⟨lo,_,hi,_⟩ := h.partition i
  have eq : i.val + q.capacity = k.val.val := Nat.sub_add_cancel k.property
  change q.batch i ≤ k.val.val ∧ k.val.val < q.batch i + q.capacity
  omega

omit h in
theorem terminal (a : q.End) :
    ∃ i : q.I, q.batch i = a.val ∧ i.val+1 = a.val := by
  have ⟨pos,hi,eq⟩ := a.property
  exact ⟨⟨a.val-1,by omega⟩,eq,by simp;omega⟩

end Valid
#assert_proof_axioms Valid.room
#assert_proof_axioms Valid.chosen
end Q
end CommVerify.DeepEP.Normal
