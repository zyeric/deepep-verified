import TailDriver

/-! Sharpness of the final four-credit gap. Delay the scanner on just
one domain that fits in a window. The other domain may be unbounded in
size. Fairness imposes no limit on the length of the delay. -/
namespace Q1.Progress.Extra
open Drop

variable {a : Input} {q : Cut} {d : D}

def Quiet (a : Input) (d : D) (q : Cut) :=
  ∀ k, k.uses (.scan d) = false → ¬ Ready a q k

theorem caught (v : Valid a q) (h : Quiet a d q) (e r s) :
    (q.port e r).report s = (q.link e s).published := by
  have room := ((v.owners e r).drain (h (.consume e r) rfl)).2.1
  exact Nat.le_antisymm (v.inspected e r s) (Nat.le_of_not_gt fun lag =>
    h (.forward e r) rfl ⟨room,s,lag⟩)

theorem otherSpace (v : Valid a q) (h : Quiet a d q) (e s) (diff : e ≠ d)
    (behind : (q.link e s).ready < a.total e s) :
    (q.link e s).ready < (q.link e s).applied + 4 := by
  have bounds := v.chain e 0 s
  have noSend : ¬ (q.link e s).sent + 2 ≤ (q.link e s).ready :=
    fun gap => h (.send e s) rfl ⟨by omega,.inl gap⟩
  have noData : ¬ (q.link e s).published < (q.link e s).sent := h (.deliver e s) rfl
  have noGrant : ¬ (q.link e s).applied < (q.link e s).issued := h (.apply e s) rfl
  have short : ¬ (q.link e s).issued + 2 ≤ (q.link e s).published :=
    fun gap => h (.issue e s) (by simp [Work.uses,Ne.symm diff])
      ⟨by omega,gap,fun r => caught v h e r s⟩
  omega

theorem allRetired (v : Valid a q) (h : Quiet a d q)
    (fits : ∀ s, a.total d s ≤ 4) : ∀ e r, (q.port e r).retired = true := by
  have joined (s) : q.joined s = true := by
    cases done : q.joined s
    · apply False.elim
      apply h (.pack s) rfl
      refine ⟨done,fun e behind => ?_⟩
      by_cases same : e = d
      · subst e; have := fits s; omega
      · exact otherSpace v h e s same behind
    · rfl
  intro e r
  cases flag : (q.port e r).retired
  · apply False.elim
    apply h (.retire e r) rfl
    refine ⟨flag,fun s => ?_⟩
    have full := v.packed s (joined s) e
    have bounds := v.chain e r s
    have report := caught v h e r s
    have delivered : ¬ (q.link e s).published < (q.link e s).sent := h (.deliver e s) rfl
    have last : ¬ (q.link e s).sent < (q.link e s).ready :=
      fun gap => h (.send e s) rfl ⟨gap,.inr full⟩
    omega
  · rfl

def untouched (a : Input) (d : D) : Run a := Drop.run .initial (.scan d)

theorem missing (a : Input) (d : D) : Drop.Missing (untouched a d) (.scan d) :=
  Drop.noScan .initial _ rfl

theorem coldScan (a : Input) (d : D) (i) : ((untouched a d).state i).scan d = {} := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [(untouched a d).next]
    simp only [World.advance,ite_eq_right ((missing a d).absent i),ih]

/-- When all readers are retired, a fresh pass that started with no
samples never issues. This includes the vote by all 32 lanes. -/
structure Blank (b : Scanner) : Prop where
  paid : ∀ s, b.issued s = 0
  empty : ∀ l, b.sample l = none
  skip : ∀ f, b.flags = some f → ∀ l, f l = true

theorem Blank.cold : Blank {} := ⟨fun _ => rfl,fun _ => rfl,by simp⟩

theorem Blank.stays {p : Ports} {b : Scanner} (h : Blank b)
    (ret : ∀ r, (p r).retired = true) : Blank (b.tick p (latest p)) := by
  unfold Scanner.tick
  split
  · exact h
  split
  · cases flag : b.flags with
    | none =>
      exact ⟨h.paid,h.empty,by simp [Scanner.observe,latest,ret]⟩
    | some f =>
      exact ⟨h.paid,by simp [Scanner.visit,h.skip f flag,h.empty],by simp [Scanner.visit]⟩
  · have empty := (Scanner.empty_iff b).mpr h.empty
    simp only [Scanner.finish,empty,ite_true]
    exact ⟨h.paid,h.empty,h.skip⟩

theorem preserved (n : Nat) (ret : ∀ r, (((untouched a d).cut n).port d r).retired = true) :
    ∀ i, Blank (((resume (untouched a d) n).state i).scan d) := by
  let u := untouched a d
  let v := resume u n
  have beforeN (i) (hi : i ≤ n) : Blank ((v.state i).scan d) := by
    change Blank (((resume (untouched a d) n).state i).scan d)
    rw [before _ n i hi,coldScan]
    exact Blank.cold
  have ended (i) (hi : n ≤ i) (r) : ((v.state i).ports d r).retired = true := by
    have start : ((v.cut n).port d r).retired = true := by
      change ((((resume u n).state n).cut a).port d r).retired = true
      rw [before _ _ _ (Nat.le_refl _)]
      exact ret r
    exact ((v.grows hi).port d r).retired start
  intro i
  change Blank ((v.state i).scan d)
  induction i with
  | zero => exact beforeN _ (Nat.zero_le _)
  | succ i ih =>
    by_cases late : n ≤ i
    · have sample : v.values i = current (v.cut i) := by
        have hot : v.offer i = fresh (cycle (roster a) .idle i) :=
          ite_eq_right (Nat.not_lt_of_ge late)
        unfold Run.values; rw [hot]
        exact World.latestValues _ _ _
      rw [v.next,sample]
      simp only [World.advance,scanCurrent]
      split
      · exact ih.stays (ended i late)
      · exact ih
    · exact beforeN _ (by omega)

/-- No final flush is needed on *either* column of the selected
domain. Other columns may be arbitrarily long and require many scans. -/
theorem skipAll (fits : ∀ s, a.total d s ≤ 4) :
    ∃ u : Run a, u.state 0 = World.initial a ∧ u.Fair ∧
      (∀ i s, ((u.state i).scan d).issued s = 0 ∧ (u.state i).heads s d = 0) ∧
      ∃ j, 0 < j ∧ Complete a (u.cut j) ∧ (∀ e r, u.Account e r j) ∧
        CommVerify.replay (World.tick a) ((List.range j).map u.offer) (World.initial a) =
          some (u.state j) := by
  obtain ⟨n,_,off⟩ := (missing a d).except
  let v := untouched a d
  let u := resume v n
  have retired := allRetired (v.valid n) off fits
  have f : u.Fair := fair v n
  have zero (i) : Blank ((u.state i).scan d) := preserved n (retired d) i
  obtain ⟨j,done,events,path,_⟩ := u.actualFinish rfl f
  have positive : 0 < j := Nat.pos_of_ne_zero (by
    rintro rfl
    exact Bool.false_ne_true (done.exited 0))
  refine ⟨u,rfl,f,?_,j,positive,done,events,path⟩
  intro i s
  have low := ((u.sound i).wire d s).grants.bound
  exact ⟨(zero i).paid s,Nat.eq_zero_of_le_zero (Nat.le_trans low (Nat.le_of_eq ((zero i).paid s)))⟩

/-- Source lengths nine and six. Each source ends in four double hits.
The longer columns need progress past the first wrap. -/
def tight : Input :=
  ⟨fun _ => 0,fun s => if s = 0 then 9 else 6,
    fun s d i => if d = 1 ∨ (s = 0 ∧ 5 ≤ i) ∨ (s = 1 ∧ 2 ≤ i) then 255 else 0,0⟩

theorem sharp :
    tight.total 0 0 = 4 ∧ tight.total 0 1 = 4 ∧ tight.total 1 0 = 9 ∧ tight.total 1 1 = 6 ∧
    ∃ u : Run tight, u.state 0 = World.initial tight ∧ u.Fair ∧
      (∀ i s, (u.state i).heads s 0 = 0 ∧ ((u.state i).scan 0).issued s = 0) ∧
      ∃ t, Complete tight (u.cut t) ∧
        (∀ s, ((u.cut t).link 0 s).published = ((u.cut t).link 0 s).applied + 4) ∧
        5 ≤ ((u.cut t).link 1 0).applied ∧ 2 ≤ ((u.cut t).link 1 1).applied := by
  have four (s) : tight.total 0 s = 4 := by decide +revert +kernel
  have nine : tight.total 1 0 = 9 := by decide +kernel
  have six : tight.total 1 1 = 6 := by decide +kernel
  obtain ⟨u,init,f,zero,j,_,done,_⟩ := skipAll (a := tight) (d := 0)
    (fun s => Nat.le_of_eq (four s))
  refine ⟨four _,four _,nine,six,u,init,f,fun i s => (zero i s).symm,j,done,?_,?_⟩
  · intro s
    have lack : ((u.cut j).link 0 s).applied = 0 := (zero j s).2
    rw [(done.links 0 s).2.2.1,four,lack]
  · have h := (done.links 1 0).2.2.2.2
    have k := (done.links 1 1).2.2.2.2
    omega

/-- Exact no-payment criterion for one chosen destination, with no
restriction on route overlap or the other destination. -/
theorem zero_iff (a : Input) (d : D) :
    (∃ u : Run a, u.state 0 = World.initial a ∧ u.Fair ∧
        ∀ i s, ((u.state i).scan d).issued s = 0) ↔ ∀ s, a.total d s ≤ 4 := by
  constructor
  · rintro ⟨u,_,f,none⟩ s
    obtain ⟨n,h⟩ := f.terminates
    have endState := h n (Nat.le_refl _)
    have paid : ((u.cut n).link d s).issued = 0 := none n s
    have eq := (endState.links d s).2.2.2.1
    have slack := (endState.links d s).2.2.2.2
    omega
  · intro fit
    obtain ⟨u,init,f,noGrant,_⟩ := skipAll (d := d) fit
    exact ⟨u,init,f,fun i s => (noGrant i s).1⟩

#assert_proof_axioms zero_iff
#assert_proof_axioms sharp
#assert_proof_axioms skipAll
#assert_proof_axioms allRetired
#assert_proof_axioms coldScan
#assert_proof_axioms Blank.stays
end Q1.Progress.Extra
