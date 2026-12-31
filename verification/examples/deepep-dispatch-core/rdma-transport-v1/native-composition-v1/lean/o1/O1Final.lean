import O1Entry

/-! Totality is a consequence of retirement for each specific input and
completion for its actual merged ticket. It is not inferred from counts. -/
namespace Q1.Progress.Output
variable {B : Launch} {v : Pair.Trace B} {d : D} {r : R} {n : Nat}

def Done (v : Pair.Trace B) (n : Nat) :=
  ∀ c, Complete (B.slice c) ((v.channel c).cut n)

theorem decidedAll {a : Input} (u : Run a) (finish : Complete a (u.cut n)) (d r s) :
    chose u d r s n = a.total d s := by
  have phase : (u.owner d r n).phase = .retired :=
    (N9.ForwarderBatch.reached_invariant ((u.sound n).endp d r).reached).retired.mp (finish.retired d r)
  rw [choice,N9.CoordinatorWindow.decided,phase]
  exact finish.reports d r s

theorem allTokens (cold : v.state 0 = Pair.initial B) (done : Done v n)
    {s : S} {t : Nat} (h : wants B d r s t) :
    ∃ e, Actual v d r n e ∧ e.key B = (s,t) := by
  obtain ⟨c,x,mem,eq,on⟩ := localize h
  let a := B.slice c
  let u := v.channel c
  let q := a.ticket d s x
  have lt : q < chose u d r s n := by rw [decidedAll u (done c)]; exact a.ticket_lt mem
  obtain ⟨i,hi,_,route⟩ := decision (congrFun cold c) lt
  rcases route with ⟨off,_⟩|⟨_,copy⟩
  · exact (Bool.false_ne_true (off.symm.trans on)).elim
  have consumed : issued u d r i < taken u d r n := by
    have full : taken u d r n = a.rows d r := ((done c).windows d r).2.1
    rw [full]
    exact Nat.lt_of_lt_of_le copy.output.2
      (Nat.le_trans (issuedMono u d r _ _ hi) (Forward.tail_bound ((u.sound n).endp d r).reached))
  exact ⟨⟨⟨c,issued u d r i⟩,s,q,x,i⟩,⟨mem,rfl,copy,consumed⟩,Prod.ext rfl eq.symm⟩

structure Prefix (v : Pair.Trace B) (d : D) (r : R) (n : Nat) : Prop where
  domain : ∀ p, Consumed v d r n p ↔
    ∃ e, Actual v d r n e ∧ e.point = p ∧ ∀ f, Actual v d r n f → f.point = p → f = e
  correct : ∀ e, Actual v d r n e → (keys B d r)[e.row B d r]? = some (e.key B)
  injective : ∀ e f, Actual v d r n e → Actual v d r n f →
    (e.key B = f.key B ∨ e.row B d r = f.row B d r) → e = f
  ordered : ∀ e f, Actual v d r n e → Actual v d r n f →
    before (e.key B) (f.key B) → e.row B d r < f.row B d r

structure Result (v : Pair.Trace B) (d : D) (r : R) (n : Nat) : Prop extends Prefix v d r n where
  delivery : ∀ s t, wants B d r s t ↔
    ∃ e, Actual v d r n e ∧ e.key B = (s,t) ∧
      ∀ f, Actual v d r n f → f.key B = (s,t) → f = e
  rows : ∀ k, k < (keys B d r).length ↔
    ∃ e, Actual v d r n e ∧ e.row B d r = k ∧
      ∀ f, Actual v d r n f → f.row B d r = k → f = e

theorem prefixSafe (cold : v.state 0 = Pair.initial B) (d r n) : Prefix v d r n := by
  refine ⟨?_,fun _ h => h.source,?_,fun _ _ h z => h.ordered z⟩
  · intro p
    constructor
    · intro h
      obtain ⟨e,found,eq⟩ := origin cold h
      exact ⟨e,found,eq,fun _ actual same => actual.byPoint found (same.trans eq.symm)⟩
    · rintro ⟨e,found,rfl,_⟩
      exact found.consumed
  · intro e f h z
    exact fun eq => Or.elim eq (h.byKey z) (h.byRow z)

theorem result (cold : v.state 0 = Pair.initial B) (done : Done v n) (d r) : Result v d r n := by
  refine ⟨prefixSafe cold d r n,?_,?_⟩
  · intro s t
    constructor
    · intro h
      obtain ⟨e,found,eq⟩ := allTokens cold done h
      exact ⟨e,found,eq,fun _ actual same => actual.byKey found (same.trans eq.symm)⟩
    · rintro ⟨e,found,eq,_⟩
      have h := found.eligible
      rw [eq] at h
      exact h
  · intro k
    constructor
    · intro lt
      let key := (keys B d r)[k]
      have atK : (keys B d r)[k]? = some key := List.getElem?_eq_getElem lt
      have good := (mem B d r key.1 key.2).mp (List.mem_of_getElem? atK)
      obtain ⟨e,h,he⟩ := allTokens cold done good
      have eq : e.row B d r = k := ((nodup B d r).getElem?_inj h.address).mp
        (h.source.trans ((congrArg some he).trans atK.symm))
      exact ⟨e,h,eq,fun _ actual same => actual.byRow h (same.trans eq.symm)⟩
    · rintro ⟨e,actual,rfl,_⟩
      exact actual.address

theorem terminal (cold : v.state 0 = Pair.initial B) (finish : v.Finished n) :
    ∀ d r, Result v d r n := result cold finish.complete

theorem fair (cold : v.state 0 = Pair.initial B) (service : v.Fair) :
    ∃ n, v.Finished n ∧ ∀ m, n ≤ m → ∀ d r, Result v d r m := by
  obtain ⟨n,h⟩ := v.actualFinish cold service
  refine ⟨n,h,fun m le => result cold ?_⟩
  intro c
  change Complete (B.slice c) ((v.state m c).cut (B.slice c))
  rw [h.stays m le]
  exact h.complete c

#assert_proof_axioms allTokens
#assert_proof_axioms prefixSafe
#assert_proof_axioms terminal
#assert_proof_axioms fair
end Q1.Progress.Output
