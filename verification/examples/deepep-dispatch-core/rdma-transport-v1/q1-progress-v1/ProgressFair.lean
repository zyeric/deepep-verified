import ProgressSuffix

namespace Q1.Progress
open N9.ForwarderBatch (State)

def ownerSite (d : D) (r : R) (f : State) : Site :=
  if Forward.waiting f then .waitCopy d r else .run d r

theorem ownerFrame (a : Input) (x : World) (read : Values) (k : Site) (d r)
    (other : k ≠ ownerSite d r (x.endp d r).owner) :
    ((x.advance a k read).endp d r).owner = (x.endp d r).owner := by
  simp only [World.advance]
  cases k with
  | run e t =>
    by_cases h : e = d ∧ t = r
    · obtain ⟨rfl,rfl⟩ := h
      cases w : Forward.waiting (x.endp e t).owner <;>
        simp [ownerSite,w,Site.port,Endpoint.tick] at other ⊢
    · simp [Site.port,h,Endpoint.tick]
  | waitCopy e t =>
    by_cases h : e = d ∧ t = r
    · obtain ⟨rfl,rfl⟩ := h
      cases w : Forward.waiting (x.endp e t).owner <;>
        simp [ownerSite,w,Site.port,Endpoint.tick] at other ⊢
    · simp [Site.port,h,Endpoint.tick]
  | receive e t | finishRead e t =>
    simp only [Site.port]
    split
    · simp only [Endpoint.tick]; split <;> rfl
    · rfl
  | start | mark | submit | deliver | apply | scan | idle => rfl

theorem ownerResponse {a : Input} {x : World} (v : x.Sound a) (d r)
    (live : (x.endp d r).owner.retiredBit = false) :
    ((x.advance a (ownerSite d r (x.endp d r).owner) (current (x.cut a))).endp d r).owner =
      Forward.step (a.cfg d r) (x.endp d r).owner (x.ports d r).head (x.tails d) := by
  let z := x.endp d r
  have tails : (fun s => max (z.owner.rdmaTail s) (min (x.tails d s) (x.tails d s))) = x.tails d := by
    funext s
    exact (by rw [Nat.min_self]; exact Nat.max_eq_right ((v.endp d r).within s))
  cases w : Forward.waiting (x.endp d r).owner with
  | false =>
    simp only [World.advance,ownerSite,w,Bool.false_eq_true,ite_false,Site.port,and_self,ite_true,
      Endpoint.tick,live,Bool.or_false]
    change Forward.step _ z.owner (min z.window.head z.window.head)
      (fun s => max (z.owner.rdmaTail s) (min (x.tails d s) (x.tails d s))) = _
    rw [tails,Nat.min_self]
    rfl
  | true =>
    simp only [World.advance,ownerSite,w,ite_true,Site.port,and_self,Endpoint.tick]
    change Forward.step _ (x.endp d r).owner _ _ = _
    cases phase : (x.endp d r).owner.phase <;> simp [Forward.waiting,phase,Forward.step] at w ⊢

def receiverSite (d : D) (r : R) (request : Option Nat) : Site :=
  if request.isSome then .finishRead d r else .receive d r

theorem receiverFrame (a : Input) (x : World) (read : Values) (k : Site) (d r)
    (other : k ≠ receiverSite d r (x.endp d r).copying) :
    ((x.advance a k read).endp d r).copying = (x.endp d r).copying := by
  simp only [World.advance]
  cases k with
  | run e t | waitCopy e t =>
    simp only [Site.port]
    split
    · simp only [Endpoint.tick]; split <;> rfl
    · rfl
  | receive e t | finishRead e t =>
    by_cases h : e = d ∧ t = r
    · obtain ⟨rfl,rfl⟩ := h
      cases w : (x.endp e t).copying <;>
        simp [receiverSite,w,Site.port,Endpoint.tick] at other ⊢
    · simp [Site.port,h,Endpoint.tick]
  | start | mark | submit | deliver | apply | scan | idle => rfl

namespace Run.Suffix
variable {a : Input} {u : Run a} {n : Nat} (h : u.Suffix n)
include h

def owners (u : Run a) (n : Nat) (d : D) (r : R) (x : State) :=
  ∃ i, n ≤ i ∧ ((u.state i).endp d r).owner = x

theorem ownerOrbit (d r) (supply : u.Schedules (.forward d r)) :
    Forward.Orbit a d r ((u.state n).ports d r) ((u.state n).tails d) (owners u n d r) := by
  refine ⟨⟨_,n,Nat.le_refl _,rfl⟩,?_,?_,?_,?_,?_,?_,(u.sound n).tailBound d,?_⟩
  · rintro _ ⟨i,_,rfl⟩; exact ((u.sound i).endp d r).reached
  · rintro _ ⟨i,_,rfl⟩; exact ((u.sound i).endp d r).healthy
  · rintro _ ⟨i,hi,rfl⟩
    exact congrArg (fun p => (p r).report) (h.ports d hi (Nat.le_refl _))
  · rintro _ ⟨i,hi,rfl⟩
    rw [← h.ports d hi (Nat.le_refl _)]
    exact ((u.sound i).endp d r).equal.symm
  · rintro _ ⟨i,hi,rfl⟩
    exact congrArg (fun p => (p r).retired) (h.ports d hi (Nat.le_refl _))
  · rintro _ ⟨i,hi,rfl⟩
    rw [← h.ports d hi (Nat.le_refl _)]
    exact ((u.sound i).endp d r).pending
  · rintro _ ⟨i,hi,rfl⟩
    let f := fun j => ((u.state j).endp d r).owner
    cases live : (f i).retiredBit with
    | true =>
      have retired := (N9.ForwarderBatch.reached_invariant
        ((u.sound i).endp d r).reached).retired.mp live
      exact ⟨i,hi,by simp [Forward.step,retired]⟩
    | false =>
      have keep (j) (off : u.site j ≠ ownerSite d r (f j)) : f (j+1) = f j := by
        unfold f; rw [u.next j]; exact ownerFrame _ _ _ _ _ _ off
      have active (j) (_ : i ≤ j) (eq : f j = f i) :
          (u.state j).waiting a (ownerSite d r (f i)) := by
        rw [← eq]
        have yes := (congrArg State.retiredBit eq).trans live
        unfold ownerSite
        split
        · assumption
        · rename_i notWaiting
          exact ⟨yes,Bool.eq_false_iff.mpr notWaiting⟩
      have enabled : u.Offered (ownerSite d r (f i)) :=
        supply _ (by unfold ownerSite; split <;> simp [Work.uses])
      obtain ⟨j,hj,site,same⟩ := Run.visit f (ownerSite d r) keep i enabled active
      have late : n ≤ j := by omega
      refine ⟨j+1,by omega,?_⟩
      have yes := (congrArg State.retiredBit same).trans live
      rw [u.next j,site,h.reads j late]
      unfold f at *
      unfold Run.cut
      rw [ownerResponse (u.sound j) d r yes,same,h.ports d late (Nat.le_refl _),
        h.tails d late (Nat.le_refl _)]

theorem noConsume (d r) (supply : u.Schedules (.consume d r)) : ¬ Ready a (u.cut n) (.consume d r) := by
  intro gap
  let req := fun i => ((u.state i).endp d r).copying
  have visit (i) (hi : n ≤ i) :
      ∃ j, i ≤ j ∧ u.site j = receiverSite d r (req j) ∧ req j = req i := by
    apply Run.visit
    · intro j off; unfold req; rw [u.next j]; exact receiverFrame _ _ _ _ _ _ off
    · apply supply; unfold receiverSite; split <;> simp [Work.uses]
    · intro j hj eq
      have lag : ((u.state j).ports d r).done < ((u.state j).ports d r).tail := by
        rw [h.ports d (by omega : n ≤ j) (Nat.le_refl _)]
        exact gap
      rw [← eq]
      cases copy : req j with
      | none =>
        exact ⟨copy,Nat.lt_of_lt_of_le lag (((u.sound j).endp d r).bounds.limit.2.2)⟩
      | some t => exact show (req j).isSome = true by rw [copy]; rfl
  have none (i) (hi : n ≤ i) : req i = none := by
    cases waiting : req i with
    | none => rfl
    | some t =>
      obtain ⟨j,hj,fire,same⟩ := visit i hi
      have hold := same.trans waiting
      have eq : u.site j = .finishRead d r := by rw [fire,hold]; rfl
      have strict : ((u.state j).ports d r).done < ((u.state (j+1)).ports d r).done := by
        rw [u.next j,eq]
        unfold req at hold
        simp only [World.advance,World.ports,Site.port,and_self,ite_true,Endpoint.tick,hold]
        exact (((u.sound j).endp d r).pull hold).2.2
      rw [h.ports d (by omega : n ≤ j) (by omega : n ≤ j+1)] at strict
      exact (Nat.lt_irrefl _ strict).elim
  obtain ⟨j,hj,fire,_⟩ := visit n (Nat.le_refl _)
  have eq : u.site j = .receive d r := by rw [fire,none j hj]; rfl
  have behind : Ready a (u.cut j) (.consume d r) := by rw [h.same j hj]; exact gap
  have openReq := none j hj
  have bad := none (j+1) (by omega)
  unfold req at openReq bad
  rw [u.next j,eq,h.reads j hj] at bad
  change ((u.state j).endp d r).window.done < ((u.state j).endp d r).window.tail at behind
  simp [World.advance,Site.port,Endpoint.tick,openReq,current,Word.value,cut,World.cut,
    World.ports,Endpoint.port,behind] at bad

theorem silent (k) (supply : u.Schedules k) : ¬ Ready a (u.cut n) k := by
  cases k with
  | pack s => exact h.noPack s supply
  | send d s => exact h.noSend d s supply
  | deliver d s => exact h.noDelivery d s supply
  | issue d s => exact h.noIssue d s supply
  | apply d s => exact h.noApply d s supply
  | exit d => exact h.noExit d supply
  | consume d r => exact h.noConsume d r supply
  | post d r => exact (h.ownerOrbit d r supply).posted
  | retire d r => exact fun en => (h.ownerOrbit d r supply).endReader en.1 en.2
  | forward d r =>
    rintro ⟨room,s,gap⟩
    exact (h.ownerOrbit d r supply).caught room s gap

end Run.Suffix

namespace Run
variable {a : Input} {u : Run a}

/-- Only the sites associated to this particular work item are needed.
The guard is checked once. It need not be permanently enabled. -/
theorem localChange (k i) (schedule : u.Schedules k) (vis : u.Visible)
    (enabled : Ready a (u.cut i) k) : ∃ j, i ≤ j ∧ u.cut i ≠ u.cut j := by
  apply Classical.byContradiction
  intro frozen
  have equal (j) (hj : i ≤ j) : u.cut j = u.cut i :=
    Eq.symm (Classical.byContradiction fun diff => frozen ⟨j,hj,diff⟩)
  obtain ⟨t,fresh⟩ := vis.fresh
  let n := max i t
  have late : i ≤ n := Nat.le_max_left _ _
  have clean : t ≤ n := Nat.le_max_right _ _
  have suffix : u.Suffix n := ⟨fun j hj => (equal j (by omega)).trans (equal n late).symm,
    fun j hj => fresh j (by omega)⟩
  exact suffix.silent k schedule (by rw [equal n late]; exact enabled)

theorem Fair.service (fair : u.Fair) : Service a u.cut :=
  fun k i enabled => localChange k i (fair.schedules k) fair.visible (enabled i (Nat.le_refl _))

/-- Conditional only on scheduling, stable rereads, transport and copy
completion, starting at any reachable prefix of this particular machine. -/
theorem Fair.terminates (fair : u.Fair) : Eventually (fun i => Complete a (u.cut i)) :=
  eventuallyComplete u.valid u.mono fair.service

#assert_proof_axioms localChange
#assert_proof_axioms Fair.service
#assert_proof_axioms Fair.terminates
end Run
end Q1.Progress
