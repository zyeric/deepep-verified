import Batch
import ReferenceExample

/-! Nonempty projection with 12 writes and deferred acknowledgements.
The two control words have separate graphs. The terminal head release
bit is actually false for plans with a relaxed final notification. -/
namespace N9.Batching.Examples
open CommVerify CommVerify.EventGraph
open N9.Reference N9.Reference.Examples
open N9.ReceiverClosure N9.ReceiverClosure.Example N9.ReceiverLanes

def serial : Schedule where
  lo j := j
  hi j := j+1
  issuer := 0
  job j := (group j).job
  committedAt j := 200000*j+5761
  sourceSafe j := 200000*j+5762
  recycle j := 200000*j+5770
  waitAt n := 200000*(n-1)+5765
  receiveFence := incoming
  overwriteFence := nextStore

variable (a : Plan)

@[simp] theorem cut (j : Nat) : a.cut serial j = j+1 := by simp [Plan.cut,serial]
@[simp] theorem rx (j : Nat) : a.enter serial demo j = incoming j := by
  simp [Plan.enter,serial,demo,ticket]
@[simp] theorem tx (j : Nat) : a.admit serial j = nextStore j := by simp [Plan.admit,serial]

theorem sender : Send a serial program obs demo ports where
  ok := ok
  layout := layout
  projects := outbound.projects
  ctl := control
  member := by intros; simp [serial]
  sameBatch := by
    intro q _ j first last _
    change q ≤ j at first
    change j < q+1 at last
    rw [show j = q by omega]
    exact ⟨rfl,rfl⟩
  committed := by intros; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  retireSource := by intros; simp [ports,serial]
  reuseAfterFull := by intros; rw [cut]; simp [ports,serial]
  last := by intros; rw [cut]; simp [ports,serial]
  commits := by intro q _ bad; rw [cut] at bad; omega
  waitRule := by intro j _ _ _; exact ⟨some j,rfl⟩
  exportAt := by
    intro j _ _ b
    unfold Plan.group
    rw [cut]
    change 10*(20000*j+b.val)+10 < 200000*(j+1-1)+5765
    omega
  boundary := by
    intro j _ s _ _ gt
    exact ⟨gt, j, Nat.le_of_lt gt,positiveSignal gt⟩
  release := by
    intro j used s wr loc _ _ _ le
    rw [cut] at le ⊢
    exact outbound.signals j used s wr loc le
  fence := by intro j _; rw [rx]; exact ⟨rfl,rfl,rfl⟩
  toFence := by intro j seen; rw [rx]; exact outbound.toFence j seen
  toIssue := by intro j seen; rw [rx]; exact outbound.toIssue j seen
  importAt := by intro j seen; rw [rx]; exact outbound.importAt j seen

-- Execute singleton batches, choosing the last actually returned credit.
def state (p : Policy) : Nat → Ring
  | 0 => empty
  | j+1 => pull p (push p (state p j) 1) (j+1)

def prior (p : Policy) (j : Nat) := push p (state p j) 1

theorem span (p : Policy) (j : Nat) : (state p j).tail = j ∧ (state p j).done = j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => simp only [state,pull]; split <;> simp [push,ih.1]

theorem chain (p : Policy) (valid : p.valid) (j : Nat) (bound : j ≤ p.total) :
    Reachable (Step p) empty (state p j) := by
  induction j with
  | zero => exact .initial
  | succ j ih =>
    have prev := ih (by omega)
    have lag := (reachable valid prev).lag
    have limit := valid.2
    obtain ⟨x,y⟩ := span p j
    have ready : Reachable (Step p) empty (prior p j) :=
      .step prev (.send (h:=(state p j).head) (n:=1) (Nat.le_refl _) (by omega)
        (by decide) (by omega))
    exact .step ready (.receive (n:=j+1) (by simp [prior,push,y]) (by simp [prior,push,x]))

theorem ready (p : Policy) (valid : p.valid) (j : Nat) (bound : j < p.total) :
    Reachable (Step p) empty (prior p j) := by
  have prev := chain p valid j (by omega)
  have lag := (reachable valid prev).lag
  have limit := valid.2
  obtain ⟨x,y⟩ := span p j
  exact .step prev (.send (h:=(state p j).head) (n:=1) (Nat.le_refl _) (by omega)
    (by decide) (by omega))

theorem logged (p : Policy) (j : Nat) (pos : 0 < (state p j).head) :
    p.notify (prior p ((state p j).head-1)).head (state p j).head = true := by
  induction j with
  | zero => change 0 < 0 at pos; omega
  | succ j ih =>
    change 0 < (pull p (prior p j) (j+1)).head at pos
    change p.notify (prior p ((pull p (prior p j) (j+1)).head-1)).head
      (pull p (prior p j) (j+1)).head = true
    unfold pull at *
    split
    · rename_i h; exact h
    · rename_i h; rw [ite_eq_right h] at pos; exact ih pos

def pick (p : Policy) (j : Nat) : Option Nat :=
  if (state p j).head = 0 then none else some ((ticket ((state p j).head-1)).poll 0)

def heads : Graph := {program with release := fun s => program.release s ∧ (a.terminal = false ∨ program.writeValue s < a.policy.total)}

theorem weaker : Consistent (heads a) obs := by
  constructor
  · exact ok.rfIsWrite
  · exact ok.rfSameAddress
  · exact ok.valueAgreement
  · exact ok.programOrderCausal
  · intro r rd rel acq sc; exact ok.directSyncCausal rd rel.1 acq sc
  · exact ok.causeTrans
  · exact ok.causeIrrefl
  · exact ok.coherenceTyped
  · exact ok.coherenceTrans
  · exact ok.coherenceIrrefl
  · exact ok.coherenceTotal
  · exact ok.causalWritesCoherent
  · exact ok.initializationCoherent
  · intro i j cause comm
    apply ok.noCommunicationCycle cause
    cases comm with
    | readsFrom r => exact .readsFrom r
    | fromRead r c => exact .fromRead r c

theorem readHead (j : Nat) :
    program.writeValue (obs.readsFrom ((ticket j).poll 0)) = j+1 :=
  (pollAt j 0).1
variable (valid : a.policy.valid) (size : a.policy.total = 12)
include valid size

theorem seen (j : Nat) (live : j < 12) :
    (state a.policy j).head ≤ j ∧ j+2 ≤ 4+(state a.policy j).head := by
  have i := reachable valid (chain a.policy valid j (by omega))
  have := (span a.policy j).2
  have := valid.2
  have := i.lag
  have := i.returned
  omega

omit valid size in
theorem originAt (k : Nat) (live : k < 12) :
    gen (obs.readsFrom ((ticket k).poll 0)) = k ∧
    program.release (obs.readsFrom ((ticket k).poll 0)) := by
  have ctl := control k live
  have rd := ctl.pollRead 0
  have eq := (atRead ((read_iff _).mp rd)).2.2.2
  have sig := (mapping outbound (q:=k) live).published
    _ (ok.rfIsWrite rd) (ok.rfSameAddress rd) (by rw [readHead]; exact Nat.lt_succ_self _)
  exact ⟨eq.trans (id_gen _ (by decide)),sig.1⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def receiver :
    Receive a serial program obs demo ports where
  pre := returned.pre
  lead := returned.lead
  rendezvous := returned.rendezvous
  endWarp := returned.endWarp
  ordinary := returned.ordinary
  tx := returned.tx
  waitAt := returned.waitAt
  phase := returned.phase
  capture := returned.capture
  success := returned.success
  loop := returned.loop
  sample := obs
  ret := returned.ret
  got := returned.got
  leave := returned.leave
  head := heads a
  legal := weaker a
  sameTail := fun i j _ _ => (pollAt i 0).2.trans (pollAt j 0).2.symm
  selected := pick a.policy
  room := by
    intro j live
    change j < 12 at live
    have upper := (seen a valid size j live).2
    change j+2 ≤ 4+((pick a.policy j).map obs.readValue).getD 0
    unfold pick
    by_cases z : (state a.policy j).head = 0
    · simp [z]; omega
    · rw [ite_eq_right z]
      simp only [Option.map_some,Option.getD_some,(pollAt _ 0).1]; omega
  observed := by
    intro j live r sel _
    change j < 12 at live
    have upper := (seen a valid size j live).1
    change pick _ j = some r at sel
    unfold pick at sel
    split at sel
    · contradiction
    rename_i pos
    obtain rfl := Option.some.inj sel
    let k := (state a.policy j).head-1
    have lt : k < 12 := by unfold k; omega
    have ctl := control k lt
    have v : (heads a).writeValue (obs.readsFrom ((ticket k).poll 0)) =
        (state a.policy j).head := (readHead k).trans (by unfold k; omega)
    refine ⟨ctl.pollRead 0,ctl.acquire 0,ctl.scope 0,prior a.policy k,
      ready a.policy valid k (by omega),?_⟩
    change (prior a.policy k).done < (heads a).writeValue (obs.readsFrom ((ticket k).poll 0)) ∧ _
    rw [v]
    have notify := logged a.policy j (by omega)
    rw [guard (by omega)]
    refine ⟨?_,?_,?_,notify⟩
    · change (state a.policy k).done < (state a.policy j).head
      rw [(span a.policy k).2]; unfold k; omega
    · change (state a.policy j).head ≤ (state a.policy k).tail+1
      rw [(span a.policy k).1]; unfold k; omega
    · change (state a.policy j).head ≤ 12; omega
  release := by
    intro j live r sel _ _ _ _ _ rel
    change j < 12 at live
    have upper := (seen a valid size j live).1
    change pick _ j = some r at sel
    unfold pick at sel
    split at sel
    · contradiction
    obtain rfl := Option.some.inj sel
    let k := (state a.policy j).head-1
    have lt : k < 12 := by unfold k; omega
    obtain ⟨g,release⟩ := originAt k lt
    refine ⟨⟨release,rel⟩,⟨rfl,rfl,rfl⟩,?_,?_⟩
    · change 200000*(program.writeValue (obs.readsFrom ((ticket k).poll 0))-1)+190000 <
        200000*(gen (obs.readsFrom ((ticket k).poll 0))+1)-40
      rw [readHead,g]; omega
    · change 200000*(gen (obs.readsFrom ((ticket k).poll 0))+1)-40 < 200000*(gen (obs.readsFrom ((ticket k).poll 0))+1)-30
      omega
  liftSync := fun r rd sync global => returned.liftSync r rd sync global
  enter := by
    intro j live r sel
    change j < 12 at live
    have upper := (seen a valid size j live).1
    change pick _ j = some r at sel
    unfold pick at sel
    split at sel
    · contradiction
    obtain rfl := Option.some.inj sel
    rw [tx]
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    let k := (state a.policy j).head-1
    change 200000*(gen ((ticket k).poll 0)+1)-20 < 200000*j+5
    rw [show gen ((ticket k).poll 0) = k from id_gen _ (by decide)]
    unfold k; omega
  overwrite := by
    intro j live
    rw [tx]
    exact returned.overwrite j live

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem linked : Chain a serial program obs demo ports (receiver a valid size) where
  count := by change 12 ≤ a.policy.total; omega
  branch := by
    intro j live r sel
    have pre := ((receiver a valid size).enter j live r sel).2
    rw [tx] at pre
    apply ports.trans pre
    change 200000*j+5 < 200000*j+5761
    omega
  tailSync := by
    intro r rd acq rel sc
    have earlier : obs.readsFrom r < r := ok.directSyncCausal rd rel acq sc
    change 10*obs.readsFrom r+10 < 10*r+10
    omega
  localReturn := by
    intro j live r sel _
    change pick a.policy j = some r at sel
    unfold pick at sel
    split at sel
    · contradiction
    obtain rfl := Option.some.inj sel
    change j < 12 at live
    have bound := (seen a valid size j live).1
    let k := (state a.policy j).head-1
    have g := (originAt k (by unfold k; omega)).1
    change 200000*(program.writeValue (obs.readsFrom ((ticket k).poll 0))-1)+190000 <
      200000*(gen (obs.readsFrom ((ticket k).poll 0))+1)-30
    rw [readHead,g]; omega
  project := by
    intro r w _ _ before
    change 200000*(gen r+1)-20 < 200000*(gen w+1)-30 at before
    change r < w
    unfold gen at before
    omega

theorem allTwelve : ∀ j, j < 12 → Correct obs demo j :=
  (transfer (sender a) (receiver a valid size) (fun _ => linked a valid size) valid).1

def endOnly : Plan := ⟨⟨12,1,false⟩,false,false,false,true⟩

omit valid size in
theorem terminalExample : ∀ j, j < 12 → Correct obs demo j :=
  allTwelve endOnly (by unfold Policy.valid; decide) rfl

def delayed : Plan := ⟨⟨12,3,true⟩,true,false,false,true⟩

omit valid size in
theorem actualRelaxation :
    (heads endOnly).release (idAt 10 576) ∧
    ¬ (heads endOnly).release (idAt 11 576) ∧
    (state delayed.policy 12).credits = 4 ∧ (state delayed.policy 12).head = 12 ∧
    pick delayed.policy 4 = some ((ticket 2).poll 0) ∧
    pick delayed.policy 5 = pick delayed.policy 4 := by
  refine ⟨⟨rfl,.inr (by decide)⟩,?_,?_⟩
  · intro rel
    have bad := rel.2
    change true = false ∨ 12 < 12 at bad
    exact (by decide : ¬ (true = false ∨ 12 < 12)) bad
  · decide +kernel

omit valid size in
theorem historyReaches : Reachable (Step delayed.policy) empty (state delayed.policy 12) :=
  chain delayed.policy (by unfold Policy.valid; decide) 12 (by decide)

-- Separate local schedule for a two-ticket batch. Its first source
-- is recycled before the shared full wait. This is not a second demo.
def pairPlan : Plan := {delayed with batchFence := true}

def two : Schedule := {serial with lo := fun _ => 0, hi := fun _ => 2}

omit valid size in
theorem twoJobs :
    two.committedAt 0 < two.sourceSafe 0 ∧ two.sourceSafe 0 < two.recycle 0 ∧
    two.recycle 0 < two.committedAt 1 ∧ two.committedAt 1 < (pairPlan.group two 0).exit ∧
    (pairPlan.group two 0).exit = (pairPlan.group two 1).exit ∧
    (pairPlan.group two 0).covers 0 ∧ (pairPlan.group two 1).covers 1 := by
  decide

#assert_proof_axioms terminalExample
#assert_proof_axioms twoJobs
#assert_proof_axioms allTwelve
#assert_proof_axioms actualRelaxation
#assert_proof_axioms historyReaches
end N9.Batching.Examples
