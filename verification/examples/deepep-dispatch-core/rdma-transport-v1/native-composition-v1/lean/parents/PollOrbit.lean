import PollRequest

/-! Supply N9's local deterministic orbit from scalar responses by this
reader. A scheduled wait-copy instruction needs no load premise. -/
namespace Q1.Progress.Extra.Poll
open N9.ForwarderBatch (State reached_invariant)

variable {a : Input} {u : Run a} {n : Nat} (flat : Plateau u n)
  (d : D) (r : R) (supply : u.Schedules (.forward d r)) (reads : OwnerReads u d r)
include flat supply reads

theorem returns {x : State} (recurs : Recurs (u.owner d r) x) (live : x.retiredBit = false) :
    Often (fun j => u.site j = ownerSite d r (u.owner d r j) ∧
      ExactAt u j ∧ ∀ head pub, Forward.step (a.cfg d r) x head pub =
        Forward.step (a.cfg d r) (u.owner d r j) head pub) := by
  have offered := supply (ownerSite d r x) (by unfold ownerSite; split <;> simp [Work.uses])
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
  have hits := scheduledAgain recurs offered active frame
  cases w : Forward.waiting x with
  | false =>
    have site : ownerSite d r x = .run d r := by simp [ownerSite,w]
    exact replies flat reads site (by rw [site] at hits; exact hits)
  | true =>
    apply hits.weaken
    intro i e
    refine ⟨by rw [e.2,e.1],?_,by rw [e.2]; intros; rfl⟩
    have site : (u.offer i).site = .waitCopy d r := e.1.trans (by simp [ownerSite,w])
    funext q l
    simp [Run.values,World.values,World.asks,site,current,Run.cut]

theorem follow {x : State} (member : Recurs (u.owner d r) x) :
    Recurs (u.owner d r) (Forward.step (a.cfg d r) x ((u.cut n).port d r).head
      ((u.state n).tails d)) := by
  obtain ⟨k,_,same,port⟩ := flat.atOwner d r member
  cases live : x.retiredBit with
  | true =>
    subst x
    have phase := (reached_invariant ((u.sound k).endp d r).reached).retired.mp live
    simpa only [Forward.step,Run.owner,phase] using member
  | false =>
    intro t
    obtain ⟨i,late,site,exactNow,agrees⟩ := returns flat d r supply reads member live (max n t)
    have ok : n ≤ i := by omega
    have yes : (u.owner d r i).retiredBit = false := by
      have eq : (u.state i).ports d r = (u.state k).ports d r :=
        (congrFun (flat.ports d i ok) r).trans port.symm
      exact (congrArg Port.retired eq).trans ((congrArg State.retiredBit same).trans live)
    refine ⟨i+1,by omega,?_⟩
    dsimp only
    rw [agrees]
    unfold ExactAt at exactNow
    unfold Run.owner at *
    rw [u.next,site,exactNow]
    unfold Run.cut
    rw [ownerResponse (u.sound i) d r yes,flat.pub d i ok]
    exact congrArg (fun p : Ports => Forward.step (a.cfg d r) _ (p r).head ((u.state n).tails d))
      (flat.ports d i ok)

theorem orbit :
    Forward.Orbit a d r ((u.cut n).port d r) ((u.state n).tails d) (Recurs (u.owner d r)) := by
  refine ⟨(ownerColors u d r).member,?_,?_,?_,?_,?_,?_,(u.sound n).tailBound d,
    fun _ => follow flat d r supply reads⟩
  · intro x m
    obtain ⟨i,_,rfl,_⟩ := flat.atOwner d r m
    exact ((u.sound i).endp d r).reached
  · intro x m
    obtain ⟨i,_,rfl,_⟩ := flat.atOwner d r m
    exact ((u.sound i).endp d r).healthy
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := flat.atOwner d r m
    exact congrArg Port.report port
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := flat.atOwner d r m
    exact ((u.sound i).endp d r).equal.symm.trans (congrArg Port.tail port)
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := flat.atOwner d r m
    exact congrArg Port.retired port
  · intro x m
    obtain ⟨i,_,rfl,port⟩ := flat.atOwner d r m
    rw [← port]
    exact ((u.sound i).endp d r).pending

#assert_proof_axioms returns
#assert_proof_axioms follow
#assert_proof_axioms orbit
end Q1.Progress.Extra.Poll
