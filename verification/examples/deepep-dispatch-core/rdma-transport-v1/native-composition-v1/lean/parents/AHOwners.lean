import AHRun

/-! A receive request reserves an absolute tail but cannot return
credit. F2's only receive transition occurs at the matching finish.
The exact caller dispatch supplies at most one shared row. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

open N9.ForwarderBatch (Event reached_invariant)
open ForwardCredit (Supplied)
variable {x y : World} {r j : R} {p : Endpoint} {pub : S → Nat}
  {h : Nat} {o' : S → Nat} {op : PortOp} {e : Event}


theorem Shared.rest (cut : Snapshot d (pre x y) v)
    (same : ∀ j, (y.endp d j).owner = (x.endp d j).owner ∧
      (y.endp d j).window = (x.endp d j).window) (a : Input) (c : D) :
    Shared a c d v y [] := by
  refine ⟨v,[],.initial,⟨fun s => ?_,fun j => (cut.outputs j).trans (same j).2.symm⟩,fun _ => rfl⟩
  let h := cut.sources s
  exact ⟨fun j => (h.lane j).trans (same j).1.symm,h.bits,h.sent,h.published,h.applied,h.cache,
    h.scanner,h.queue⟩

theorem Shared.off (cut : Snapshot d (pre x y) v)
    (stay : ∀ j, j ≠ r → y.endp d j = x.endp d j)
    (quiet : (y.endp d r).owner = (x.endp d r).owner ∧
      (y.endp d r).window = (x.endp d r).window) (a : Input) (c : D) :
    Shared a c d v y [] := by
  apply Shared.rest cut
  intro j
  by_cases eq : j = r
  · subst j; exact quiet
  rw [stay j eq]; exact ⟨rfl,rfl⟩

theorem finishPeer (cut : Snapshot d (pre x y) v) (ok : x.Sound a)
    (stay : ∀ j, j ≠ r → y.endp d j = x.endp d j)
    {n : Nat} (read : (x.endp d r).copying = some n)
    (done : y.endp d r = {(x.endp d r) with
      window := N9.Batching.pull (a.policy d r) (x.endp d r).window n,copying := none})
    (c : D) :
    Shared a c d v y [.receive r n] := by
  have recv : (v.output r).done < n ∧ n ≤ (v.output r).tail := by
    rw [cut.outputs]; exact (ok.endp d r).receipt n read
  have edge := Act.receive (d := link a c d) (p := a.policy d) (s := v) (r := r) recv.1 recv.2
  refine ⟨_,_,Reuse.Trace.initial.append edge,⟨?_,?_⟩,?_⟩
  · intro s
    have h := cut.sources s
    refine ⟨?_,h.bits,h.sent,h.published,h.applied,h.cache,h.scanner,h.queue⟩
    intro j
    change (v.input s).lane j = _
    rw [h.lane]
    by_cases eq : j = r
    · subst j; rw [done]
    rw [stay j eq]
  · intro j
    by_cases eq : j = r
    · subst j
      simp only [ForwardCredit.Pipeline.reply,CommVerify.Completion.bind_same,cut.outputs,done]
    simp only [ForwardCredit.Pipeline.reply,CommVerify.Completion.bind,eq,↓reduceIte,stay j eq]
    exact cut.outputs j
  intro s
  simp [labels,tags]

theorem oneOwner (cut : Snapshot d (pre x y) v) (ok : x.Sound a)
    (stay : ∀ j, j ≠ r → y.endp d j = x.endp d j)
    (pubSame : ∀ j, (y.wire d j).published = (x.wire d j).published)
    (step : y.endp d r = (x.endp d r).tick a d r (x.tails d) op) (c : D) :
    Shared a c d v y
      (peerTags (x.endp d r) r ((x.endp d r).event a d r (x.tails d) op) op) := by
  have idle (eq : y.endp d r = x.endp d r) : Shared a c d v y [] :=
    Shared.off cut stay (by rw [eq]; exact ⟨rfl,rfl⟩) a c
  cases op with
  | rest => exact idle step
  | run h o =>
    simp only [Endpoint.tick,Endpoint.event] at step ⊢
    split at step
    · rename_i off
      rw [ite_eq_left off]
      exact idle step
    · rename_i on
      rw [ite_eq_right on]
      apply forwardRow cut ok stay step pubSame
      intro stopped
      exact on (by simp [(reached_invariant (ok.endp d r).reached).retired.mpr stopped])
  | waitCopy =>
    simp only [Endpoint.tick,Endpoint.event] at step ⊢
    split at step
    · rename_i on
      rw [ite_eq_left on]
      apply forwardRow cut ok stay step pubSame
      intro stopped
      simp [Forward.waiting,stopped] at on
    · rename_i off
      rw [ite_eq_right off]
      exact idle step
  | receive n =>
    apply Shared.off cut stay
    rw [step]
    simp only [Endpoint.tick]
    split <;> exact ⟨rfl,rfl⟩
  | finishRead =>
    cases pending : (x.endp d r).copying with
    | none =>
      simp only [Endpoint.tick,Endpoint.event,peerTags,pending] at step ⊢
      exact idle step
    | some n =>
      simp only [Endpoint.tick,Endpoint.event,peerTags,pending] at step ⊢
      exact finishPeer cut ok stay pending step c

theorem selectRow (a : Input) (d : D) (x : World) (k : Site) (val : Values) :
    ((∀ r, k.port val d r = .rest) ∧ ownerTags a d x k val = []) ∨
    (∃ r, (∀ j, j ≠ r → k.port val d j = .rest) ∧ (∀ s, k.wire val d s = .rest) ∧
      ownerTags a d x k val = peerTags (x.endp d r) r
        ((x.endp d r).event a d r (x.tails d) (k.port val d r)) (k.port val d r)) := by
  cases k with
  | run e r | waitCopy e r | receive e r | finishRead e r =>
    by_cases same : e = d
    · refine .inr ⟨r,?_,fun _ => rfl,?_⟩
      · intro j ne
        simp [Site.port,Ne.symm ne]
      · simp [ownerTags,same]
    · left; simp [ownerTags,Site.port,same]
  | _ => exact .inl ⟨fun _ => rfl,rfl⟩

theorem ownerStage (cut : Snapshot d (beforeOwners u i) v) (c : D) :
    Shared a c d v (u.state (i+1)) (ownerTags a d (u.state i) (u.site i) (u.values i)) := by
  have tick (r : R) : (u.state (i+1)).endp d r =
      ((u.state i).endp d r).tick a d r ((u.state i).tails d) ((u.site i).port (u.values i) d r) := by
    rw [u.next]; rfl
  rcases selectRow a d (u.state i) (u.site i) (u.values i) with ⟨off,empty⟩ | ⟨r,other,wire,tagged⟩
  · rw [empty]
    apply Shared.rest (x := u.state i) cut
    intro j
    rw [tick,off]
    exact ⟨rfl,rfl⟩
  rw [tagged]
  apply oneOwner cut (u.sound i) _ _ (tick r)
  · intro j ne
    rw [tick,other j ne]; rfl
  intro j
  rw [u.next]
  simp only [World.advance,Wire.pub_credit,wire,Wire.attempt]

#assert_proof_axioms oneOwner
#assert_proof_axioms ownerStage
end Q1.Progress.CreditBridge.Lift
