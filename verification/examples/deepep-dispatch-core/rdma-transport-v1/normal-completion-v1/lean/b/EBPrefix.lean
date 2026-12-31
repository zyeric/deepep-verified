import EBWalk

/-! Recover source ranks and both encoded channel prefixes from the
original launch. The rank offset is shared by the two channels. -/
namespace Q1.Progress.Output.Evening.Layout
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat.Sparse.Dual.Final.Dispatch (W32)

variable (B : Launch) (d : D) (r : R) (c : D)

def pre : Q.Prefix where
  rankBase s := if s = 0 then 0 else (sourceKeys B d r 0).length
  start s := (B.words c d r s).nvlStart
  finish s := (B.words c d r s).nvlEnd

theorem count (s : S) :
    (Chain.selected (Bridge.packets B d c) r s).length = (B.slice c).rowCount d r s := by
  simp [Chain.selected,Bridge.packets,Input.rowCount,List.filter_map,Function.comp_def]

theorem rank : (sourceKeys B d r 0).length =
    (B.slice 0).rowCount d r 0 + (B.slice 1).rowCount d r 0 := by
  rw [splitSource,List.length_append,length,length]

theorem adjacent : Safe.adjacent (pre B d r 0) (pre B d r 1) := by
  refine ⟨rfl,?_,fun s => ⟨(B.adjacent d r s).2.2.1,(B.adjacent d r s).2.2.2.1,rfl⟩⟩
  simp [pre,Q.Prefix.decode,Launch.words,Input.encode,rank]
  omega

theorem space :
    (pre B d r c).seed 0 + (Chain.selected (Bridge.packets B d c) r 0).length ≤
      (pre B d r c).seed 1 := by
  rw [count]
  rcases two c with h|h <;> subst c <;>
    simp [Q.Prefix.seed,pre,Launch.words,Q.Prefix.decode,Input.encode,rank] <;> omega

private theorem limits (fit : (keys B d r).length * 96 < 2^32) (s : S) :
    -(2^31 : Int) < (pre B d r c).finish s ∧
    ((pre B d r c).seed s + (B.slice c).rowCount d r s)*96 < W32 := by
  rw [sizeEq,Input.rows_eq,Input.rows_eq] at fit
  rcases two c with h|h <;> subst c <;> rcases two s with e|e <;> subst s <;>
    simp [pre,Launch.words,Q.Prefix.seed,Q.Prefix.decode,Input.encode,rank,W32] <;> omega

theorem valid {q : Q} (fit : (keys B d r).length * 96 < 2^32)
    (base : q.base = (pre B d r c).seed)
    (targets : q.targets = Chain.selected (Bridge.packets B d c) r)
    (cap : q.capacity = 4) (size : q.n = (B.slice c).rows d r) :
    (pre B d r c).matchesQ q ∧ Q.small (pre B d r c) q := by
  constructor
  · intro s
    have lo := (limits B d r c fit s).1
    refine ⟨⟨Int.le_of_lt lo,?_⟩,by rw [base],?_⟩
    · simp [pre,Launch.words,Input.encode] <;> omega
    · rw [targets,count]
      simp [pre,Q.Prefix.decode,Launch.words,Input.encode] <;> omega
  · refine ⟨?_,by rw [cap];decide,?_⟩
    · rw [sizeEq] at fit
      rw [size,cap]
      rcases two c with h|h <;> subst c <;> omega
    · intro s
      rw [base,targets,count]
      exact limits B d r c fit s

#assert_proof_axioms adjacent
#assert_proof_axioms valid
#print axioms valid
end Q1.Progress.Output.Evening.Layout
