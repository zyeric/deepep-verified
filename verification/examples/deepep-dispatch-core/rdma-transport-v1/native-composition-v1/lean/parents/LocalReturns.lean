import OwnerColors

namespace Q1.Progress.Extra
open N9.ForwarderBatch (State reached_invariant)

variable {a : Input} {u : Run a} {n : Nat}

structure Plateau (u : Run a) (n : Nat) : Prop where
  same : ∀ j, n ≤ j → u.cut j = u.cut n

/-- A recurring local register state with a waiting PC really is
executed cofinally. Between visits, all other actions frame the PC. -/
theorem scheduledAgain {α : Type} {f : Nat → α} {x : α} {k : Site}
    (recurs : Recurs f x) (offered : u.Offered k)
    (waiting : ∀ i, f i = x → (u.state i).waiting a k)
    (frame : ∀ i, f i = x → u.site i ≠ k → f (i+1) = f i) :
    Often (SameTry u k (fun i => f i = x)) := by
  intro t
  obtain ⟨i,late,there⟩ := recurs t
  apply Classical.byContradiction
  intro missed
  have stays (j) (hj : i ≤ j) : f j = x := by
    induction hj with
    | refl => exact there
    | @step l hl ih =>
      have other : u.site l ≠ k := fun h => missed ⟨l,Nat.le_trans late hl,h,ih⟩
      exact (frame l ih other).trans ih
  obtain ⟨j,hi,hit⟩ := offered i (fun j hj => waiting j (stays _ hj))
  exact missed ⟨j,by omega,hit,stays j hi⟩

theorem tryOwner (d r) (supply : u.Schedules (.forward d r))
    (load : ∀ f, Response u (.run d r) (fun i => u.owner d r i = f) (ExactAt u))
    {x : State} (recurs : Recurs (u.owner d r) x) (live : x.retiredBit = false) :
    Often (fun i => SameTry u (ownerSite d r x) (fun i => u.owner d r i = x) i ∧ ExactAt u i) := by
  have service := supply (ownerSite d r x) (by unfold ownerSite; split <;> simp [Work.uses])
  have active (i) (same : u.owner d r i = x) :
      (u.state i).waiting a (ownerSite d r x) := by
    have eq := (congrArg State.retiredBit same).trans live
    unfold ownerSite
    split
    · rename_i yes
      exact show Forward.waiting (u.owner d r i) = true by rw [same]; exact yes
    · rename_i no
      exact ⟨eq,show Forward.waiting (u.owner d r i) = false by
        rw [same]; exact Bool.eq_false_iff.mpr no⟩
  have frame (i) (same : u.owner d r i = x) (off : u.site i ≠ ownerSite d r x) :
      u.owner d r (i+1) = u.owner d r i := by
    rw [← same] at off
    unfold Run.owner
    rw [u.next]
    exact ownerFrame _ _ _ _ _ _ off
  have hits := scheduledAgain recurs service active frame
  cases w : Forward.waiting x with
  | false =>
    have site : ownerSite d r x = .run d r := by simp [ownerSite,w]
    rw [site] at hits ⊢
    exact load _ hits
  | true =>
    apply hits.weaken
    intro i e
    refine ⟨e,?_⟩
    have site : (u.offer i).site = .waitCopy d r := e.1.trans (by simp [ownerSite,w])
    funext q l
    simp [Run.values,World.values,World.asks,site,current,Run.cut]

namespace Plateau
variable (h : Plateau u n)
include h

theorem ports (d : D) (i) (hi : n ≤ i) : (u.state i).ports d = (u.cut n).port d :=
  congrArg (fun q => q.port d) (h.same i hi)

theorem pub (d : D) (i) (hi : n ≤ i) : (u.state i).tails d = (u.state n).tails d :=
  funext fun s => congrArg (fun q => (q.link d s).published) (h.same i hi)

theorem atOwner (d r) {x : State} (recurs : Recurs (u.owner d r) x) :
    ∃ i, n ≤ i ∧ u.owner d r i = x ∧ (u.state i).ports d r = (u.cut n).port d r := by
  obtain ⟨i,hi,e⟩ := recurs n
  exact ⟨i,hi,e,congrFun (h.ports d i hi) r⟩

theorem ownerOrbit (d r) (supply : u.Schedules (.forward d r))
    (load : ∀ f, Response u (.run d r) (fun i => u.owner d r i = f) (ExactAt u)) :
    Forward.Orbit a d r ((u.cut n).port d r) ((u.state n).tails d) (Recurs (u.owner d r)) := by
  refine ⟨(ownerColors u d r).member,?_,?_,?_,?_,?_,?_,(u.sound n).tailBound d,?_⟩
  · intro x m
    obtain ⟨i,_,rfl,_⟩ := h.atOwner d r m
    exact ((u.sound i).endp d r).reached
  · intro x m
    obtain ⟨i,_,rfl,_⟩ := h.atOwner d r m
    exact ((u.sound i).endp d r).healthy
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := h.atOwner d r m
    exact congrArg Port.report port
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := h.atOwner d r m
    exact ((u.sound i).endp d r).equal.symm.trans (congrArg Port.tail port)
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := h.atOwner d r m
    exact congrArg Port.retired port
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := h.atOwner d r m
    rw [← port]
    exact ((u.sound i).endp d r).pending
  · intro x m
    cases live : x.retiredBit with
    | true =>
      obtain ⟨i,_,rfl,_⟩ := h.atOwner d r m
      have phase := (reached_invariant ((u.sound i).endp d r).reached).retired.mp live
      simpa only [Forward.step,Run.owner,phase] using m
    | false =>
      intro t
      obtain ⟨i,late,⟨site,same⟩,fresh⟩ := tryOwner d r supply load m live (max n t)
      have ok : n ≤ i := by omega
      have yes := (congrArg State.retiredBit same).trans live
      rw [← same] at site
      refine ⟨i+1,by omega,?_⟩
      unfold ExactAt at fresh
      unfold Run.owner at *
      dsimp only
      rw [u.next,site,fresh]
      unfold Run.cut
      rw [ownerResponse (u.sound i) d r yes,same,h.pub d i ok]
      exact congrArg (fun p : Ports => Forward.step (a.cfg d r) x (p r).head ((u.state n).tails d))
        (h.ports d i ok)

end Plateau

#assert_proof_axioms scheduledAgain
#assert_proof_axioms tryOwner
#assert_proof_axioms Plateau.ownerOrbit
end Q1.Progress.Extra
