import O1Serial

/-! For this specific strengthened program, every consistent execution
has the same payload readback. No witness execution is substituted. -/
namespace Q1.Progress.Output.Direct.Ideal
open CommVerify.EventGraph
open CommVerify.DeepEP.Normal
variable {B : Launch} {v : Pair.Trace B} {d : D} {n : Nat}
  {a : Bytes B d} {X : Execution (Op v d n) Nat}

theorem alias {x y : Row v d n} {t u : Stage} (same : cell y u = cell x t) :
    cell y t = cell x t ∧ ticket y t = ticket y u := by
  cases t <;> cases u <;> simp only [cell,Cell.rdma.injEq,Cell.nvl.injEq,Cell.tile.injEq,
    Cell.output.injEq,reduceCtorEq] at same <;> try contradiction
  · exact ⟨by simp [cell,same.1,same.2.1,same.2.2.1],rfl⟩
  · exact ⟨by simp [cell,same.1,same.2.1,same.2.2.1],rfl⟩
  · exact ⟨by simp [cell,same.1,same.2.1],rfl⟩
  · exact ⟨by simp only [cell,Cell.output.injEq]; exact ⟨same.1,same.2.1,trivial⟩,rfl⟩

theorem planes (v : Pair.Trace B) (n : Nat) (a : Bytes B d) :
    Layout (program v n a) (mapping v d n) := by
  intro t
  refine ⟨fun _ => rfl,fun x => written x t,fun _ h => h,fun _ => rfl,fun _ => rfl,?_⟩
  intro x w wr addr
  cases w with
  | get => contradiction
  | put z j =>
    change access (Op.put (v := v) (d := d) (n := n) z j) = .write at wr
    change z = cell x t at addr
    subst z
    rw [access] at wr
    split at wr
    · rename_i active
      obtain ⟨y,u,h,p⟩ := active
      right
      obtain ⟨loc,q⟩ := alias h
      refine ⟨y,loc,?_⟩
      change Op.put (cell x t) j = Op.put (cell y t) (ticket y t)
      rw [loc,q,p]
    · contradiction

variable (ok : Consistent (program v n a) X)
include ok

theorem order : Ordered X (mapping v d n) := by
  constructor
  · intro x t
    apply ok.programOrderCausal
    exact ⟨rfl,Nat.lt_succ_self _⟩
  · intro x y t loc lt
    apply ok.programOrderCausal
    exact ⟨loc,show 2*ticket x t+1 < 2*ticket y t by omega⟩

theorem operation : Operations (program v n a) X (mapping v d n) a := by
  have all := planes v n a
  have value (x : Row v d n) (t : Stage) :
      X.readValue ((mapping v d n).read x t) = payload a x t := by
    rw [ok.valueAgreement ((all t).reader x),current ok all (order ok)]
    exact data a x t
  refine ⟨fun x f => data a x (.rdma f),?_,?_,?_⟩
  · intro x u
    rw [value]
    exact data a x (.slot u)
  · intro x w
    rw [value]
    exact data a x (.tile w)
  · intro x f
    simp only [value,payload]
    exact data a x (.output f)

theorem allFields (cold : v.state 0 = Pair.initial B) :
    ∀ x : Row v d n, Observed X (mapping v d n) a x ∧
      ∀ l, scatter cold X (mapping v d n) l x = some (x.item.row B d x.r) := by
  have all := observe ok (planes v n a) (order ok) (operation ok)
  exact fun x => ⟨all x,fun l => scatter_ok cold all l x⟩

#assert_proof_axioms planes
#assert_proof_axioms operation
#assert_proof_axioms allFields
end Q1.Progress.Output.Direct.Ideal
