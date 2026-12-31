import ProgressPaths

namespace Q1.Progress
open CommVerify.Readers

/-- The threshold triggers a payment of the full delta, which may be odd. -/
theorem Scanner.delta (x : Scanner) (p : Ports) (o : ScanRead) (s : S) :
    (x.tick p o).issued s = x.issued s ∨ x.issued s + 2 ≤ (x.tick p o).issued s := by
  simp only [tick]
  split
  · exact .inl rfl
  split
  · split <;> exact .inl rfl
  simp only [finish]
  split
  · exact .inl rfl
  simp only [paid]
  split
  · exact .inl rfl
  simp [Credit.commitHead]
  split <;> omega

variable {a : Input} {x : World}

theorem World.paid (hx : Reach a x) (d s) :
    (x.scan d).issued s = 0 ∨ 2 ≤ (x.scan d).issued s := by
  induction hx with
  | initial => exact .inl rfl
  | @step y _ _ fired ih =>
    obtain ⟨k,edge⟩ := fired
    obtain rfl := Option.some.inj edge
    simp only [advance]
    split
    · have h := (y.scan d).delta (y.ports d) (scanRead (y.values a k) d) s
      omega
    · exact ih

theorem World.short (hx : Reach a x) (d s) (tiny : a.total d s < 2) :
    (x.scan d).issued s = 0 ∧ x.heads s d = 0 := by
  have h : x.heads s d ≤ (x.scan d).issued s := ((valid hx).wire d s).grants.bound
  have b : (x.scan d).issued s ≤ a.total d s := Nat.le_trans ((valid hx).issued d 0 s)
    (Nat.le_trans (((valid hx).endp d 0).bound s) ((valid hx).tailBound d s))
  have := paid hx d s
  omega

theorem World.sourceHead (hx : Reach a x) (d r) (policy : a.nvlLag = 0) :
    (x.ports d r).head = (x.ports d r).done := by
  have inv := N9.Batching.reachable (a.policy_valid d r) ((valid hx).endp d r).ring
  have lag := inv.lag
  have eq : (a.policy d r).threshold = 1 := by simp [Input.policy,policy]
  rw [eq] at lag
  exact Nat.le_antisymm inv.returned (Nat.le_of_lt_succ lag)

namespace Pair
def client (a : Launch) := round (a := a) .initial

/-- Same global clock for the replay, the two terminal cuts, and all
subsequent stutters. This also exercises the empty launch's exit code. -/
def Witness (a : Launch) :=
  (client a).Fair ∧ ∃ n, 0 < n ∧
    CommVerify.replay (tick a) ((List.range n).map (client a).offer) (initial a) =
      some ((client a).state n) ∧
    (∀ c, Complete (a.slice c) (((client a).state n c).cut (a.slice c))) ∧
    ∀ i, n ≤ i → (client a).state i = (client a).state n

theorem witnesses (a : Launch) : Witness a := by
  have fairClock : (client a).Fair := fair .initial
  obtain ⟨n,done,stays⟩ := (client a).remains fairClock
  have positive : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact Bool.false_ne_true ((done 0).exited 0))
  exact ⟨fairClock,n,positive,(client a).replay n,done,stays⟩

end Pair

namespace Cases

theorem launches :
    Pair.Witness uneven ∧ Pair.Witness vacant ∧ Pair.Witness omitted ∧ Pair.Witness single ∧
    Pair.Witness {uneven with nvlLag := 1} ∧ Pair.Witness {uneven with nvlLag := 2} :=
  ⟨Pair.witnesses _,Pair.witnesses _,Pair.witnesses _,Pair.witnesses _,
   Pair.witnesses _,Pair.witnesses _⟩

theorem noFinalFlush :
    ∃ u : Run one, u.Fair ∧ u.state 0 = World.initial one ∧
      (∀ i d, ((u.state i).scan d).issued 0 = 0 ∧ (u.state i).heads 0 d = 0) ∧
      Eventually (fun i => Complete one (u.cut i) ∧ ∀ d,
        (u.state i).tails d 0 = 1 ∧ ((u.state i).scan d).exited = true ∧
        ((u.state i).ports d 0).head = 1) := by
  let u := roundRun (a := one) .initial
  have hf : u.Fair := fairFrom .initial
  obtain ⟨n,h⟩ := hf.terminates
  have total (d) : one.total d 0 = 1 := by decide +revert +kernel
  have rows (d) : one.rows d 0 = 1 := by decide +revert +kernel
  refine ⟨u,hf,rfl,fun i d => World.short (u.reached i) d 0 (by rw [total]; decide),
    n,fun i hi => ⟨h i hi,?_⟩⟩
  intro d
  have done := h i hi
  exact ⟨(done.links d 0).2.2.1.trans (total d),done.exited d,
    (done.windows d 0).2.2.trans (rows d)⟩

theorem noRoute :
    let a := omitted.slice 1
    let u := roundRun (a := a) .initial
    a.count 0 = 2 ∧ a.total 0 0 = 0 ∧ a.total 1 0 = 0 ∧
    (u.cut 0).joined 0 = false ∧ u.Fair ∧ Eventually (fun i =>
      Complete a (u.cut i) ∧ ((u.state i).tx 0).packed 0 = true ∧
      ((u.state i).tx 0).packed 1 = true) := by
  intro a u
  have fair : u.Fair := fairFrom .initial
  obtain ⟨t,h⟩ := fair.terminates
  refine ⟨rfl,rfl,rfl,by decide +kernel,fair,t,fun i hi => ⟨h i hi,?_⟩⟩
  have join : ((u.state i).tx 0).joined a 0 = true := (h i hi).joined 0
  exact ⟨(of_decide_eq_true join 0 (by decide +kernel)).1,
    (of_decide_eq_true join 1 (by decide +kernel)).1⟩

theorem shortService :
    ∃ offers y, CommVerify.replay (World.tick one) offers reported = some y ∧
      (∀ o ∈ offers, (Work.post 0 0).uses o.site = true) ∧
      Grows (reported.cut one) (y.cut one) ∧ y.cut one ≠ reported.cut one := by
  have guard : Ready one (reported.cut one) (.post 0 0) := by
    change (reported.ports 0 0).postedInputs < (reported.ports 0 0).seen
    decide +kernel
  obtain ⟨n,_,before,m,diff,path⟩ := localPath posting _ guard
  refine ⟨_,_,path,?_,m,diff⟩
  intro o mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact (before i (List.mem_range.mp hi)).1

#assert_proof_axioms launches
#assert_proof_axioms noFinalFlush
#assert_proof_axioms noRoute
#assert_proof_axioms shortService
end Cases
end Q1.Progress
