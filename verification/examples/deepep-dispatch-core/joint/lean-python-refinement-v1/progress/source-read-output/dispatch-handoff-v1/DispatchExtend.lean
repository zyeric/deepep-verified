import DispatchWitness
import DispatchJoin

namespace N9.Handoff.Witness
open CommVerify.EventGraph JointReceiver
open N9.ReceiverClosure N9.ReceiverClosure.Example N9.Reference
open N9.Batching N9.Batching.Examples Reference.Examples

-- Empty queues share no writes with the 12-ticket control example.
def idle : Run := { demo with used := 0, t.limit := 0, buffer := 2 }
def noneLeft : Plan := { endOnly with policy.total := 0 }

theorem blank : Layout program idle where
  length := Nat.le_refl _
  index := by intro q h; exact (Nat.not_lt_zero q h).elim
  writer := by intro q h; exact (Nat.not_lt_zero q h).elim
  identity := by intro q h; exact (Nat.not_lt_zero q h).elim
  reader := by intro q h; exact (Nat.not_lt_zero q h).elim
  owners := by
    intro z _ eq
    change (slot z).1 = 2 at eq
    unfold slot at eq
    split at eq <;> contradiction

theorem idleSend : Send noneLeft serial program obs idle ports where
  ok := ok
  layout := blank
  projects := (sender endOnly).projects
  ctl := by intro q h; exact (Nat.not_lt_zero q h).elim
  member := by intro q h; exact (Nat.not_lt_zero q h).elim
  sameBatch := by intro q h; exact (Nat.not_lt_zero q h).elim
  committed := by intro q h; exact (Nat.not_lt_zero q h).elim
  retireSource := by intro q h; exact (Nat.not_lt_zero q h).elim
  reuseAfterFull := by intro q h; exact (Nat.not_lt_zero q h).elim
  last := by intro q h; exact (Nat.not_lt_zero q h).elim
  commits := by intro q h; exact (Nat.not_lt_zero q h).elim
  waitRule := by intro q h; exact (Nat.not_lt_zero q h).elim
  exportAt := by intro q h; exact (Nat.not_lt_zero q h).elim
  boundary := by intro q h; exact (Nat.not_lt_zero q h).elim
  release := by intro q h; exact (Nat.not_lt_zero q h).elim
  fence := by intro q h; exact (Nat.not_lt_zero q h).elim
  toFence := by intro q h; exact (Nat.not_lt_zero q h).elim
  toIssue := by intro q h; exact (Nat.not_lt_zero q h).elim
  importAt := by intro q h; exact (Nat.not_lt_zero q h).elim

def idleReceive : Receive noneLeft serial program obs idle ports where
  pre := fixed.pre
  lead := by intro q h; exact (Nat.not_lt_zero _ h).elim
  rendezvous := by intro q h; exact (Nat.not_lt_zero _ h).elim
  endWarp := fixed.endWarp
  ordinary := by intro q h; exact (Nat.not_lt_zero _ h).elim
  tx := fixed.tx
  waitAt := fixed.waitAt
  phase := fixed.phase
  capture := by intro q h; exact (Nat.not_lt_zero _ h).elim
  success := by intro q h; exact (Nat.not_lt_zero _ h).elim
  loop := by intro q h; exact (Nat.not_lt_zero _ h).elim
  head := fixed.head
  sample := fixed.sample
  legal := fixed.legal
  sameTail := by intro q _ h; exact (Nat.not_lt_zero q h).elim
  selected := fixed.selected
  room := by intro q h; exact (Nat.not_lt_zero _ h).elim
  ret := fixed.ret
  got := fixed.got
  leave := fixed.leave
  observed := by intro q h; exact (Nat.not_lt_zero _ h).elim
  release := by intro q h; exact (Nat.not_lt_zero _ h).elim
  liftSync := fixed.liftSync
  enter := by intro q h; exact (Nat.not_lt_zero _ h).elim
  overwrite := by intro q h; exact (Nat.not_lt_zero _ h).elim

theorem idleChain : Chain noneLeft serial program obs idle ports idleReceive where
  count := Nat.le_refl _
  branch := by intro q h; exact (Nat.not_lt_zero q h).elim
  tailSync := (linked endOnly (by unfold Policy.valid; decide) rfl).tailSync
  localReturn := by intro q h; exact (Nat.not_lt_zero q h).elim
  project := (linked endOnly (by unfold Policy.valid; decide) rfl).project

def vacant (src : Source) (xs : List Image) : Queue src xs where
  p := program
  x := obs
  d := idle
  path := .reference idleSend idleReceive (fun _ => idleChain) (by unfold Policy.valid; decide)
  issued := Nat.zero_le _
  bind := by intro q img; simp [idle]

theorem compatible (src : Source) (dst : Fin 2) (r : Fin 8) (xs : List Image)
    (len : xs.length = (orderedOutput (wanted dst r)).length) (strong : Bool) :
    ∃ q : Queue src xs, q.d.used = xs.length ∧ q.d.t.limit = xs.length := by
  rw [Joint.total,CoordinatorWindow.rows] at len
  split at len
  · refine ⟨referenceChoice src xs strong len,?_⟩
    unfold referenceChoice
    split <;> exact ⟨len.symm,len.symm⟩
  · exact ⟨vacant src xs,len.symm,len.symm⟩

-- Any retiring symbolic trace, not just a chosen merge order, has
-- compatible NVL witnesses for the projections of all sixteen queues.
theorem extend {s : JointSender.Composition.State} (reach : Reached s)
    (retired : ∀ d r, (s.delivery.joint.lanes d r).forwarder.retired = true)
    (src : Source) (strong : Bool) :
    ∃ a : ∀ d r, Queue src (Handoff.selected s d r),
      ∀ d r, (a d r).d.used = (Handoff.selected s d r).length ∧
        Queue.Result src d r (fun pos => ((a d r).stores d r).reverse.lookup pos) := by
  have ex (d r) := compatible src d r _ (drained reach (retired d r)) strong
  let a := fun d r => Classical.choose (ex d r)
  have used d r := (Classical.choose_spec (ex d r)).1
  have all := normalDispatch reach src a retired used
    (fun d r pos => ((a d r).stores d r).reverse.lookup pos) (fun _ _ _ => rfl)
  exact ⟨a,fun d r => ⟨used d r,(all d r).2⟩⟩

#assert_proof_axioms idleChain
#assert_proof_axioms extend
end N9.Handoff.Witness
