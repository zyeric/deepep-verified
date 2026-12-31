import ProgressCases
import ProgressChannels

/-! Finite witnesses are clients of the same step relation as arbitrary
runs. They are not used as premises in any of the progress proofs. -/
namespace Q1.Progress

def walk (a : Input) (x : World) (sites : List Site) : World :=
  sites.foldl (fun y k => y.advance a k (current (y.cut a))) x

theorem walk.replay (a : Input) (x : World) (ks : List Site) :
    CommVerify.replay (World.tick a) (ks.map fresh) x = some (walk a x ks) := by
  induction ks generalizing x with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons,CommVerify.replay,World.tick,fresh,World.latestValues,
      Option.bind_some]
    exact ih _

theorem walk.reach {a : Input} {x : World} (hx : World.Reach a x) (ks : List Site) :
    World.Reach a (walk a x ks) :=
  CommVerify.replay_reachable _ hx (walk.replay a x ks)

namespace Cases
abbrev one := single.slice 0

def locked := walk one (World.initial one) [.start 0 0,.mark 0 0 0]
def marked := walk one locked [.mark 0 0 0]
def sent := walk one marked [.submit 0 0]
def published := walk one sent [.deliver 0 0]
def inspected (r : R) := walk one published (List.replicate 6 (.run 0 r))
def reported := walk one (inspected 0) [.waitCopy 0 0,.run 0 0]
def announced := walk one reported [.run 0 0]
def receiving := walk one announced [.receive 0 0]
def readBack := walk one receiving [.finishRead 0 0]
def skipped := walk one (inspected 7) [.run 0 7,.run 0 7,.run 0 7]

theorem held : World.Reach one locked := walk.reach .initial _
theorem packed : World.Reach one marked := walk.reach held _
theorem queued : World.Reach one sent := walk.reach packed _
theorem visible : World.Reach one published := walk.reach queued _
theorem routed (r) : World.Reach one (inspected r) := walk.reach visible _
theorem posting : World.Reach one reported := walk.reach (routed _) _
theorem copying : World.Reach one receiving := walk.reach (walk.reach posting _) _
theorem read : World.Reach one readBack := walk.reach copying _
theorem skip : World.Reach one skipped := walk.reach (routed _) _

theorem sourceEdges :
    ((locked.tx 0).lane 0).held = some 0 ∧ locked.ready 0 0 = 0 ∧
    marked.ready 0 0 = 1 ∧ marked.ready 1 0 = 0 ∧ (marked.wire 0 0).sent = 0 ∧
    (sent.wire 0 0).data = [1] ∧ sent.tails 0 0 = 0 ∧ published.tails 0 0 = 1 := by
  decide +kernel

theorem copiesAndStore :
    Forward.waiting ((inspected 0).endp 0 0).owner = true ∧
    ((inspected 0).ports 0 0).report 0 = 0 ∧ (reported.ports 0 0).report 0 = 1 ∧
    (reported.ports 0 0).postedInputs = 0 ∧ (reported.ports 0 0).tail = 0 ∧
    (announced.ports 0 0).postedInputs = 1 ∧ (announced.ports 0 0).tail = 1 ∧
    (receiving.endp 0 0).copying = some 1 ∧ (receiving.ports 0 0).done = 0 ∧
    (readBack.ports 0 0).done = 1 ∧ (readBack.ports 0 0).head = 1 := by
  decide +kernel

theorem emptyBatch :
    (skipped.ports 0 7).report 0 = 1 ∧ (skipped.ports 0 7).postedInputs = 1 ∧
    (skipped.endp 0 7).window.announcements = 1 ∧ (skipped.ports 0 7).tail = 0 ∧
    (skipped.ports 0 7).retired = true := by
  decide +kernel

/-- Ordinal one grabs the lock first. The other contender's failed CAS does
not release the lock, and the successful high bit alone cannot be sent. -/
def racing := walk left (World.initial left) [.start 0 2,.start 0 0,.mark 0 2 0]
def blocked := walk left racing [.mark 0 0 0]
def hole := walk left blocked [.mark 0 2 0,.submit 0 0]
def filled := walk left hole [.mark 0 0 0,.mark 0 0 0,.submit 0 0]

theorem contention : World.Reach left filled ∧
    ((racing.tx 0).lane 0).held = some 1 ∧ (blocked.tx 0).lane 0 = (racing.tx 0).lane 0 ∧
    ((hole.tx 0).lane 0).board.bits.getLsbD 1 = true ∧
    hole.ready 0 0 = 0 ∧ (hole.wire 0 0).sent = 0 ∧
    filled.ready 0 0 = 2 ∧ (filled.wire 0 0).data = [2] := by
  exact ⟨walk.reach (walk.reach (walk.reach (walk.reach .initial _) _) _) _, by decide +kernel⟩

#assert_proof_axioms sourceEdges
#assert_proof_axioms copiesAndStore
#assert_proof_axioms emptyBatch
#assert_proof_axioms contention
end Cases
end Q1.Progress
