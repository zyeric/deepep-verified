import MNSource
import O1Receive
import O1Events

/-! Forwarder journal and receiver-side release sites, on the
original clock. A pull can advance done without notifying the head. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Writes
open N9.ForwarderBatch (State Event Step reached_invariant)
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
variable {a : Input} {u : Run a} {i x : Nat} {d : D} {r : R}

def Released (u : Run a) (d : D) (r : R) (i x : Nat) :=
  u.site i = .finishRead d r ∧ ((u.state i).endp d r).copying = some x ∧
    (a.policy d r).notify (((u.state i).endp d r).window.head) x = true

private theorem noRelease (z : Endpoint) (pub) (op : PortOp) (off : op ≠ .finishRead) :
    (z.tick a d r pub op).window.head = z.window.head := by
  cases op <;> simp [Endpoint.tick,Endpoint.go,Endpoint.write] at *
  all_goals split <;> simp [N9.Batching.push] <;> try split <;> rfl

private theorem finishOp {s : Site} {load : Values} (h : s.port load d r = .finishRead) :
    s = .finishRead d r := by
  cases s <;> simp [Site.port] at h
  all_goals (try split at h) <;> simp_all

theorem releasedUp (up : ((u.state i).endp d r).window.head <
    ((u.state (i+1)).endp d r).window.head) :
    Released u d r i ((u.state (i+1)).endp d r).window.head := by
  rw [Output.tick] at up ⊢
  have side : (u.site i).port (u.values i) d r = .finishRead := by
    apply Classical.byContradiction
    exact fun off => Nat.ne_of_lt up (noRelease _ _ _ off).symm
  refine ⟨finishOp side,?_⟩
  rw [side] at up ⊢
  cases h : ((u.state i).endp d r).copying with
  | none => simp [Endpoint.tick,h] at up
  | some n =>
    cases tell : (a.policy d r).notify (((u.state i).endp d r).window.head) n <;>
      simp [Endpoint.tick,h,N9.Batching.pull,tell] at up ⊢

theorem Released.value (hit : Released u d r i x) :
    ((u.state (i+1)).endp d r).window.head = x := by
  obtain ⟨site,load,notify⟩ := hit
  rw [Output.tick,site]
  simp [Site.port,Endpoint.tick,load,N9.Batching.pull,notify]

theorem tailEq (u : Run a) (d r i) :
    (Word.nvlTail d r).value (u.cut i) = Output.posted u d r i := ((u.sound i).endp d r).equal

theorem postedUp (up : (Word.nvlTail d r).value (u.cut i) <
    (Word.nvlTail d r).value (u.cut (i+1))) :
    u.event d r i = some (.publishNvl ((Word.nvlTail d r).value (u.cut (i+1)))) := by
  rw [tailEq,tailEq] at up
  obtain ⟨event,_,eq⟩ := Output.postedAt (j := Output.posted u d r i) ⟨Nat.le_refl _,up⟩
  rw [tailEq,eq]
  exact event

theorem publishValue (hit : u.event d r i = some (.publishNvl x)) :
    (Word.nvlTail d r).value (u.cut (i+1)) = x := by
  have inversion {pre post : State} (edge : Step (a.cfg d r) pre (.publishNvl x) post) :
      post.nvlPublished = x := by cases edge; rfl
  rw [tailEq]
  exact inversion (u.emitted hit)

theorem retireValue (hit : u.event d r i = some (.retire (a.cfg d r).owner)) :
    (Word.retired d r).value (u.cut (i+1)) = 1 := by
  have retired : ((u.cut (i+1)).port d r).retired = true :=
    (reached_invariant ((u.sound (i+1)).endp d r).reached).retired.mpr
      ((N9.ForwarderBatch.step_retires_iff (u.emitted hit)).mpr rfl)
  change ((u.cut (i+1)).port d r).retired.toNat = 1
  rw [retired]; rfl

theorem retiredUp (cold : u.state 0 = World.initial a)
    (up : (Word.retired d r).value (u.cut i) <
      (Word.retired d r).value (u.cut (i+1))) :
    u.event d r i = some (.retire (a.cfg d r).owner) ∧
      (Word.retired d r).value (u.cut (i+1)) = 1 := by
  have bit : ((u.cut (i+1)).port d r).retired = true := by
    change _ < ((u.cut (i+1)).port d r).retired.toNat at up
    cases b : ((u.cut (i+1)).port d r).retired with
    | false => rw [b] at up; exact False.elim (Nat.not_lt_zero _ up)
    | true => rfl
  obtain ⟨j,early,hit,_⟩ := u.stopped cold d r bit
  have eq : j = i := by
    apply Nat.le_antisymm (Nat.le_of_lt_succ early)
    apply Nat.le_of_not_gt
    intro before
    have growth := Q1.Progress.Evening.monotone u (.retired d r) (Nat.succ_le_of_lt before)
    rw [retireValue hit] at growth
    change _ < ((u.cut (i+1)).port d r).retired.toNat at up
    rw [bit] at up
    exact Nat.not_lt_of_ge growth up
  subst j
  exact ⟨hit,retireValue hit⟩

#assert_proof_axioms releasedUp
#assert_proof_axioms Released.value
#assert_proof_axioms tailEq
#assert_proof_axioms postedUp
#assert_proof_axioms publishValue
#assert_proof_axioms retireValue
#assert_proof_axioms retiredUp
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Writes
