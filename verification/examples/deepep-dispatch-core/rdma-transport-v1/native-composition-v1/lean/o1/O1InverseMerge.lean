import O1Inverse
import O1Report

/-! An input query may identify a row even before that row is present.
Only successes of the second lookup describe consumed entries. The
snapshots must be from the same cold trace and the same clock. -/
namespace Q1.Progress.Output.Inverse

variable (x : D → Snapshot) (B : Launch) (d : D) (r : R)

def items : List Item := (List.finRange 2).flatMap fun c =>
  (List.range ((x c).entries d r).length).filterMap fun j =>
    (x c).read B d r ⟨c,j⟩

def atRow (k : Nat) := (items x B d r).find? fun e => decide (e.row B d r = k)

def pull (s : S) (t : Nat) := (query B d r s t).bind (atRow x B d r)

variable {x B d r} {v : Pair.Trace B} {n k t : Nat} {e : Item} {s : S}
variable (cold : v.state 0 = Pair.initial B) (snap : ∀ c, x c = observe v c d r n)
include cold snap

theorem member : e ∈ items x B d r ↔ Actual v d r n e := by
  rw [items,List.mem_flatMap]
  constructor
  · rintro ⟨c,_,found⟩
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp found
    rw [snap c] at eq
    exact ((observedRead cold d r n ⟨c,j⟩ e).mp eq).1
  · intro h
    refine ⟨e.point.channel,List.mem_finRange _,List.mem_filterMap.mpr ⟨e.point.index,?_,?_⟩⟩
    · rw [List.mem_range,snap,observe,sample_ledger (congrFun cold _),ledgerSize (congrFun cold _)]
      exact h.consumed
    · rw [snap]
      exact (observedRead cold d r n e.point e).mpr ⟨h,rfl⟩

theorem returned (found : atRow x B d r k = some e) :
    Actual v d r n e ∧ e.row B d r = k := by
  unfold atRow at found
  have eq := List.find?_some found
  exact ⟨(member cold snap).mp (List.mem_of_find?_eq_some found), of_decide_eq_true eq⟩

theorem atRow_iff : atRow x B d r k = some e ↔ Actual v d r n e ∧ e.row B d r = k := by
  refine ⟨returned cold snap,?_⟩
  rintro ⟨h,rfl⟩
  cases found : atRow x B d r (e.row B d r) with
  | none =>
    unfold atRow at found
    have off := List.find?_eq_none.mp found e ((member cold snap).mpr h)
    exact (off (decide_eq_true rfl)).elim
  | some f =>
    obtain ⟨z,eq⟩ := returned cold snap found
    exact congrArg some (z.byRow h eq)

theorem pull_iff : pull x B d r s t = some e ↔ Actual v d r n e ∧ e.key B = (s,t) := by
  rw [pull,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j,q,f⟩
    obtain ⟨h,rfl⟩ := (atRow_iff cold snap).mp f
    exact ⟨h,Option.some.inj (h.source.symm.trans (query_iff.mp q))⟩
  · rintro ⟨h,eq⟩
    refine ⟨e.row B d r,query_iff.mpr ?_,(atRow_iff cold snap).mpr ⟨h,rfl⟩⟩
    exact h.source.trans (congrArg some eq)

theorem recovered (found : pull x B d r s t = some e) :
    recover v d r n e.point = some e ∧
    ∀ p f, recover v d r n p = some f → f.key B = (s,t) → p = e.point ∧ f = e := by
  obtain ⟨h,key⟩ := (pull_iff cold snap).mp found
  refine ⟨readItem cold h,?_⟩
  intro p f eq kf
  obtain ⟨z,rfl⟩ := (recover_iff cold).mp eq
  have same := z.byKey h (kf.trans key.symm)
  exact ⟨congrArg Item.point same,same⟩

theorem delivery (done : Done v n) :
    query B d r s t = some k ↔ ∃ e, atRow x B d r k = some e ∧ e.key B = (s,t) := by
  constructor
  · intro q
    have loc := query_iff.mp q
    obtain ⟨z,h,eq,_⟩ := ((result cold done d r).rows k).mp (List.getElem?_eq_some_iff.mp loc).choose
    refine ⟨z,(atRow_iff cold snap).mpr ⟨h,eq⟩,?_⟩
    rw [← eq,h.source] at loc
    exact Option.some.inj loc
  · rintro ⟨z,f,eq⟩
    obtain ⟨h,rfl⟩ := (atRow_iff cold snap).mp f
    exact query_iff.mpr (h.source.trans (congrArg some eq))

theorem complete_iff (done : Done v n) :
    pull x B d r s t = none ↔ ¬ wants B d r s t := by
  constructor
  · intro no yes
    obtain ⟨z,h,eq⟩ := allTokens cold done yes
    have ok := (pull_iff cold snap).mpr ⟨h,eq⟩
    rw [no] at ok
    contradiction
  · intro off; rw [pull,miss off]; rfl

#assert_proof_axioms atRow_iff
#assert_proof_axioms pull_iff
#assert_proof_axioms recovered
#assert_proof_axioms delivery
#assert_proof_axioms complete_iff
end Q1.Progress.Output.Inverse
