import ProgressWorkers
import ODRetryWatch

/-! A single instruction is selected from the *current* Q1 owner.
The finite scheduler carries no token, data word, queue length or success bit.
Physical transport and completion are separate from instruction issue. -/
namespace Q1.OccurrenceDelivery.SourceCall.Retry.Crew
open Q1.Progress
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- The six role families are logical. A link is a progress engine,
and port/read include completion polls in this particular scheduler. -/
inductive Role
  | sender (s : S) (w : W)
  | senderCoord (s : S)
  | link (d : D) (s : S)
  | forwardCoord (d : D)
  | forward (d : D) (r : R)
  | reader (d : D) (r : R)
  deriving DecidableEq

inductive Cell
  | instruction (w : Worker)
  | deliver (d : D) (s : S)
  | applyCredit (d : D) (s : S)
  | fullWait (d : D) (r : R)
  | returned (d : D) (r : R)
  deriving DecidableEq

abbrev Actor := D × Role

/-- With two RDMA ranks, the destination order starts at (c+s)%2.
Reserve and the two contenders form three distinct opportunities. -/
def phases (c : D) : Role → List Cell
  | .sender s w => [.instruction (.reserve s w), .instruction (.lane s w 0),
                     .instruction (.lane s w 1)]
  | .senderCoord s =>
    if c = s then [.instruction (.submit 0 s), .instruction (.submit 1 s)]
    else [.instruction (.submit 1 s), .instruction (.submit 0 s)]
  | .link d s => [.deliver d s, .applyCredit d s]
  | .forwardCoord d => [.instruction (.scan d)]
  | .forward d r => [.instruction (.run d r), .fullWait d r]
  | .reader d r => [.instruction (.receive d r), .returned d r]

def belongs (a : Input) (x : World) (w : Worker) (k : Site) : Bool :=
  decide (k.worker = some w) && @decide (x.waiting a k) (Watch.waitingDec x a k)

theorem belongs_iff {a : Input} {x : World} {w : Worker} {k : Site} :
    belongs a x w k = true ↔ k.worker = some w ∧ x.waiting a k := by
  simp only [belongs, Bool.and_eq_true, decide_eq_true_eq]

def seek (a : Input) (x : World) (w : Worker) : List Site → Site
  | [] => .idle
  | k :: rest => if belongs a x w k then k else seek a x w rest

def resolve (a : Input) (x : World) : Cell → Site
  | .instruction w => seek a x w (roster a)
  | .deliver d s => .deliver d s
  | .applyCredit d s => .apply d s
  | .fullWait d r => .waitCopy d r
  | .returned d r => .finishRead d r

variable {a : Input} {x : World} {k : Site} {w : Worker}

theorem seek_one (safe : x.Sound a) (wait : x.waiting a k)
    (key : k.worker = some w) {xs : List Site} (mem : k ∈ xs) :
    seek a x w xs = k := by
  induction xs with
  | nil => simp at mem
  | cons u us ih =>
    rw [seek]
    split
    · rename_i yes
      obtain ⟨who,on⟩ := belongs_iff.mp yes
      have same (s) : Tx.Same a s (x.tx s) (x.tx s) :=
        ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
      exact World.uniqueWorker safe safe same on wait who key
    · rename_i no
      rcases List.mem_cons.mp mem with eq | later
      · subst u; exact False.elim (no (belongs_iff.mpr ⟨key,wait⟩))
      · exact ih later

theorem current (safe : x.Sound a) (wait : x.waiting a k)
    (key : k.worker = some w) :
    resolve a x (.instruction w) = k :=
  seek_one safe wait key (listed wait)

/-- One fixed phase handles a *given* site in every sound state where
it is waiting. It can select different tokens in other states. -/
theorem assigned (c : D) (k : Site) (nz : k ≠ .idle) :
    ∃ r cell, cell ∈ phases c r ∧ ∀ (a : Input) (x : World),
      x.Sound a → x.waiting a k → resolve a x cell = k := by
  cases k with
  | idle => exact False.elim (nz rfl)
  | start s t =>
    exact ⟨.sender s (Input.warp t), .instruction (.reserve s (Input.warp t)),
      by simp [phases], fun _ _ safe wait => current safe wait rfl⟩
  | mark s t d =>
    refine ⟨.sender s (Input.warp t), .instruction (.lane s (Input.warp t) d),
      ?_, fun _ _ safe wait => current safe wait rfl⟩
    rcases two d with rfl | rfl <;> simp [phases]
  | submit d s =>
    refine ⟨.senderCoord s, .instruction (.submit d s), ?_,
      fun _ _ safe wait => current safe wait rfl⟩
    rcases two d with rfl | rfl <;> by_cases h : c = s <;> simp [phases,h]
  | scan d => exact ⟨.forwardCoord d, .instruction (.scan d),
      by simp [phases], fun _ _ safe wait => current safe wait rfl⟩
  | run d r => exact ⟨.forward d r, .instruction (.run d r),
      by simp [phases], fun _ _ safe wait => current safe wait rfl⟩
  | receive d r => exact ⟨.reader d r, .instruction (.receive d r),
      by simp [phases], fun _ _ safe wait => current safe wait rfl⟩
  | deliver d s => exact ⟨.link d s, .deliver d s,
      by simp [phases], fun _ _ _ _ => rfl⟩
  | apply d s => exact ⟨.link d s, .applyCredit d s,
      by simp [phases], fun _ _ _ _ => rfl⟩
  | waitCopy d r => exact ⟨.forward d r, .fullWait d r,
      by simp [phases], fun _ _ _ _ => rfl⟩
  | finishRead d r => exact ⟨.reader d r, .returned d r,
      by simp [phases], fun _ _ _ _ => rfl⟩

#assert_proof_axioms belongs_iff
#assert_proof_axioms seek_one
#assert_proof_axioms current
#assert_proof_axioms assigned
end Q1.OccurrenceDelivery.SourceCall.Retry.Crew
