import ProgressSchedule

namespace Q1.Progress

theorem Tx.stopped {x : Tx} {a : Input} {s : S} (joined : x.joined a s = true)
    (h : D → Nat) (op) : x.attempt a s h op = x := by
  have all (t) (valid : t < a.count s) := of_decide_eq_true joined t (List.mem_range.mpr valid)
  cases op with
  | rest => rfl
  | start t obs =>
    by_cases ok : t < a.count s
    · simp [attempt,(all _ ok).1]
    · simp [attempt,ok]
  | mark t d =>
    by_cases hit : t ∈ a.tokens d s
    · have seen := (all _ (((a.mem d s t).mp hit).1)).2 d hit
      have same : (fun e => if e = d then (x.lane d).mark (a.ticket d s t) else x.lane e) =
          x.lane := by
        funext e
        split
        · subst e; simp [Lane.mark,seen]
        · rfl
      simp only [attempt]
      split
      · rw [same]
      · rfl
    · simp [attempt,hit]

theorem Endpoint.Sound.stopped {x : Endpoint} {a : Input} {d r pub} (v : x.Sound a d r pub)
    (retired : x.port.retired = true) (done : x.port.done = x.port.tail)
    (op) : x.tick a d r pub op = x := by
  have phase := (N9.ForwarderBatch.reached_invariant v.reached).retired.mp retired
  have quiet : Forward.waiting x.owner = false := by simp [Forward.waiting,phase]
  have noCopy : x.copying = none := by
    cases h : x.copying with
    | none => rfl
    | some k =>
      have := v.receipt _ h
      change x.window.done = x.window.tail at done
      omega
  change x.window.done = x.window.tail at done
  change x.owner.retiredBit = true at retired
  cases op <;> simp [tick,quiet,retired,noCopy,done]
  intro impossible; omega

theorem Wire.Sound.stopped {x : Wire} {n ready issued} (v : x.Sound n ready issued)
    (full : x.sent = ready) (landed : x.published = x.sent) (credited : x.applied = issued)
    (op) : x.attempt n ready op = x := by
  have data := v.data
  rw [landed] at data
  have grants := v.grants
  rw [credited] at grants
  cases op with
  | rest => rfl
  | deliver => simp [attempt,data.drained]
  | apply => simp [attempt,grants.drained]
  | submit obs =>
    have off : ¬ x.sent < min obs ready := by omega
    simp [attempt,off]

namespace World
variable {a : Input} {x : World}

theorem drained (v : x.Sound a) (done : Complete a (x.cut a)) (d s) :
    (x.wire d s).data = [] ∧ (x.wire d s).grants = [] ∧ ((x.tx s).lane d).held = none := by
  obtain ⟨_,sent,pub,applied,_⟩ := done.links d s
  have q := (v.wire d s).data
  have g := (v.wire d s).grants
  have same : (x.wire d s).published = (x.wire d s).sent := pub.trans sent.symm
  have ack : (x.wire d s).applied = (x.scan d).issued s := applied
  rw [same] at q
  rw [ack] at g
  refine ⟨q.drained,g.drained,?_⟩
  cases owner : ((x.tx s).lane d).held with
  | none => rfl
  | some i =>
    obtain ⟨⟨t,hit,_,rfl⟩,miss⟩ := ((v.tx s).lane d).holder _ owner
    have joined : (x.tx s).joined a s = true := done.joined s
    have all := of_decide_eq_true joined t (List.mem_range.mpr ((a.mem d s t).mp hit).1)
    exact (miss (all.2 d hit)).elim

theorem closed (v : x.Sound a) (done : Complete a (x.cut a)) (k read) :
    x.advance a k read = x := by
  have sender (s) (op) := Tx.stopped (x := x.tx s) (a := a) (s := s) (done.joined s) (x.heads s) op
  have recv (d r) (op) := (v.endp d r).stopped (done.retired d r)
    ((done.windows d r).2.1.trans (done.windows d r).1.symm) op
  have wire (d s) (op) : (x.wire d s).attempt (a.total d s) (x.ready d s) op = x.wire d s := by
    obtain ⟨full,sent,landed,ack,_⟩ := done.links d s
    exact (v.wire d s).stopped (sent.trans full.symm) (landed.trans sent.symm) ack op
  have scan (d) (o) : (x.scan d).tick (x.ports d) o = x.scan d := by
    have ended : (x.scan d).exited = true := done.exited d
    simp [Scanner.tick,ended]
  simp [advance,sender,recv,scan,wire,Wire.credit]

theorem complete_iff (hx : Reach a x) :
    Complete a (x.cut a) ↔ ∀ offer, tick a offer x = some x := by
  constructor
  · intro done offer
    simp [tick,closed (valid hx) done]
  · intro stopped
    apply Classical.byContradiction
    intro unfinished
    obtain ⟨k,y,edge,ne⟩ := executable hx unfinished
    exact ne (Option.some.inj ((stopped (fresh k)).symm.trans edge))

end World

theorem Run.stays {a : Input} (u : Run a) {i} (complete : Complete a (u.cut i)) :
    ∀ j, i ≤ j → u.state j = u.state i := by
  intro j hj
  induction hj with
  | refl => rfl
  | @step k _ ih =>
    rw [u.next k,ih]
    exact World.closed (u.sound i) complete _ _

theorem Run.Fair.terminal {a : Input} {u : Run a} (fair : u.Fair) :
    ∃ i, Complete a (u.cut i) ∧ ∀ j, i ≤ j → u.state j = u.state i := by
  obtain ⟨i,h⟩ := fair.terminates
  exact ⟨i,h i (Nat.le_refl _),u.stays (h i (Nat.le_refl _))⟩

#assert_proof_axioms World.complete_iff
#assert_proof_axioms World.drained
#assert_proof_axioms Run.Fair.terminal
end Q1.Progress
