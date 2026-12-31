import EVControl
import BContract

/-! Endpoint membership, not just non-emptiness. Queue contents are
observed on the actual paired state before tick k. No successful suffix
is required for the occurrence test. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
open Extra.Fifo (history submitted landed issued applied occurrence)
open WireLog (cutAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

variable {l u i j k x : Nat} {xs : List Nat}
    {f g : Nat → Nat}

theorem bounds (inbox : Inbox l xs u) (mem : x ∈ xs) : l < x ∧ x ≤ u := by
  induction inbox with
  | nil => simp at mem
  | cons lt more ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · subst x
      exact ⟨lt,more.bound⟩
    have within := ih tail
    exact ⟨Nat.lt_trans lt within.1,within.2⟩

theorem contents (partition0 : history f k = history g k ++ xs)
    (sorted0 : Inbox (g k) xs (f k)) (mono : ∀ i j, i ≤ j → g i ≤ g j) :
    x ∈ xs ↔ (∃ i, i < k ∧ Extra.Fifo.At f i x) ∧ ¬ ∃ j, j < k ∧ Extra.Fifo.At g j x := by
  rw [← occurrence,← occurrence,partition0,List.mem_append]
  constructor
  · intro mem
    refine ⟨.inr mem,?_⟩
    intro earlier
    obtain ⟨j,lt,prior⟩ := (occurrence g k x).mp earlier
    have hi := mono (j+1) k lt
    rw [prior.2] at hi
    exact Nat.not_le.mpr (bounds sorted0 mem).1 hi
  rintro ⟨cases0,absent⟩
  exact cases0.resolve_left absent

theorem position (mono : ∀ i j, i ≤ j → f i ≤ f j) (here0 : Extra.Fifo.At f i x) :
    (∃ r, r < k ∧ Extra.Fifo.At f r x) ↔ i < k := by
  constructor
  · rintro ⟨r,lt,hit⟩
    exact (Extra.Fifo.unique mono hit here0) ▸ lt
  exact fun lt => ⟨i,lt,here0⟩

theorem interval (partition0 : history f k = history g k ++ xs)
    (sorted0 : Inbox (g k) xs (f k))
    (mf : ∀ i j, i ≤ j → f i ≤ f j) (mg : ∀ i j, i ≤ j → g i ≤ g j)
    (enqueue : Extra.Fifo.At f i x) (dequeue : Extra.Fifo.At g j x) :
    x ∈ xs ↔ i < k ∧ k ≤ j := by
  rw [contents partition0 sorted0 mg,position mf enqueue,position mg dequeue,Nat.not_lt]

variable {B : Launch} {v : Pair.Trace B} {c d : D} {s : S}
    (cold : v.state 0 = Pair.initial B)
local notation "ch" => v.channel c

structure Queued (v : Pair.Trace B) (k : Nat) : Prop where
  data : ∀ c d s x,
    x ∈ (cutAt v k).data c d s ↔
      (∃ i, i < k ∧ Extra.Fifo.At (submitted (v.channel c) d s) i x) ∧
      ¬ ∃ j, j < k ∧ Extra.Fifo.At (landed (v.channel c) d s) j x
  credit : ∀ c d s x,
    x ∈ (cutAt v k).grants c d s ↔
      (∃ i, i < k ∧ Extra.Fifo.At (issued (v.channel c) d s) i x) ∧
      ¬ ∃ j, j < k ∧ Extra.Fifo.At (applied (v.channel c) d s) j x

include cold in
theorem queued (k : Nat) : Queued v k := by
  have safe := Native.Joint.safeAt v cold k
  constructor
  · intro c d s x
    exact contents ((safe.channels c).fifo d s).1 (((v.channel c).sound k).wire d s).data
      (fun _ _ le => (((v.channel c).grows le).link d s).published)
  intro c d s x
  exact contents ((safe.channels c).fifo d s).2 (((v.channel c).sound k).wire d s).grants
    (fun _ _ le => (((v.channel c).grows le).link d s).applied)

include cold in
theorem dataAt (post : Extra.Fifo.At (submitted ch d s) i x)
    (arrive : Extra.Fifo.At (landed ch d s) j x) (k : Nat) :
    x ∈ (cutAt v k).data c d s ↔ i < k ∧ k ≤ j :=
  interval (((Native.Joint.safeAt v cold k).channels c).fifo d s).1 (((ch).sound k).wire d s).data
    (fun _ _ le => (((ch).grows le).link d s).sent)
    (fun _ _ le => (((ch).grows le).link d s).published) post arrive

include cold in
theorem grantAt (issue : Extra.Fifo.At (issued ch d s) i x)
    (applyAt : Extra.Fifo.At (applied ch d s) j x) (k : Nat) :
    x ∈ (cutAt v k).grants c d s ↔ i < k ∧ k ≤ j :=
  interval (((Native.Joint.safeAt v cold k).channels c).fifo d s).2 (((ch).sound k).wire d s).grants
    (fun _ _ le => (((ch).grows le).link d s).issued)
    (fun _ _ le => (((ch).grows le).link d s).applied) issue applyAt

theorem dataWait (mem : x ∈ (cutAt v k).data c d s) :
    (v.state k c).waiting (B.slice c) (.deliver d s) := by
  have ord := bounds ((((v.channel c).sound k).wire d s).data) mem
  exact Nat.lt_of_lt_of_le ord.1 ord.2

theorem grantWait (mem : x ∈ (cutAt v k).grants c d s) :
    (v.state k c).waiting (B.slice c) (.apply d s) := by
  have ord := bounds ((((v.channel c).sound k).wire d s).grants) mem
  exact Nat.lt_of_lt_of_le ord.1 ord.2

#assert_proof_axioms bounds
#assert_proof_axioms contents
#assert_proof_axioms position
#assert_proof_axioms interval
#assert_proof_axioms queued
#assert_proof_axioms dataAt
#assert_proof_axioms grantAt
#assert_proof_axioms dataWait
#assert_proof_axioms grantWait
#print axioms queued
#print axioms grantAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
