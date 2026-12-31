import AHCompleteReceipt
import AHNoSnapshot

/-! The anomalous cache value can actually be used for reuse.
For any completing continuation preserving the poll, one and the same
receipt records a sample of 1 and an actual payment of at least 2. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace Underpay
open Trial (actual input)
open NativeVote (CompleteReceipt)
variable {v' : Run input}

theorem keepPoll (same : Same (run i) v' (i+1)) (sample : Sampled (run i) 0 0 Underpay.w i 1)
    (pack : Pack (run i) 0 4 i) :
    Sampled v' 0 0 Underpay.w i 1 ∧ Pack v' 0 4 i := by
  unfold Sampled Request observed Extra.Fifo.applied Pack at *
  rw [←same.site (Nat.lt_succ_self i),←same.values (Nat.lt_succ_self i),
    ←same.state (Nat.le_refl (i+1)),←same.state (Nat.le_succ i)]
  exact ⟨sample,pack⟩

theorem realMark (same : Same (run i) v' (i+1)) (sample : Sampled (run i) 0 0 Underpay.w i 1)
    (pack : Pack (run i) 0 4 i) (done : Complete input (v'.cut n)) (c : D) :
    ∃ m h, i < m ∧ CompleteReceipt v' c 0 0 n m 4 h ∧
      h.token = 4 ∧ h.read = i ∧ h.pack = i ∧ h.sample = 1 ∧ 2 ≤ h.amount ∧
      (∀ j, applied v' 0 0 j ≠ h.sample) ∧ (∀ f, ¬Exact v' c 0 (m+1+f)) := by
  obtain ⟨ask,on⟩ := keepPoll same sample pack
  have init : v'.state 0 = World.initial input := same.1.symm
  obtain ⟨m,h,proof⟩ := NativeVote.finish init done
    (by rw [Trial.geometry.1]; decide : 4 < input.total 0 0) (by decide) c
  have prior := proof.paid
  have hit := (prior.all 0 ⟨by decide,by decide⟩).2.2.1.token
  have tok : h.token = 4 :=
    Drop.sameToken hit (by decide +kernel : 4 ∈ input.tokens 0 0)
      (prior.ticket.trans (show input.ticket 0 0 4 = 4 by decide +kernel).symm)
  have a := prior.pack
  rw [tok] at a
  have admittedAt := NativeVote.packedOnce a on
  have left := prior.before
  have right := prior.after
  have byPack := prior.byPack
  have warp : h.warp = Underpay.w := congrArg Input.warp tok
  have read : h.read = i := Nat.le_antisymm (by omega)
    (Nat.le_of_not_gt (fun lt => prior.last i lt (by omega) (warp.symm ▸ ask.1)))
  have request := prior.sampled
  rw [read,warp] at request
  have claim := request.2.2.1.symm.trans ask.2.2.1
  have high := prior.threshold
  have gap : h.sample ≠ h.amount := by omega
  refine ⟨m,h,by omega,proof,tok,read,admittedAt,claim,by omega,
    prior.covers.skipped (Ne.symm gap),?_⟩
  rintro f ⟨_,_,path⟩
  exact gap (prior.recognized path (by omega)).1

theorem persists :
    ∃ i, Same actual (run i) i ∧ Breaks (run i) 0 i ∧
      ∀ v : Run input, Same (run i) v (i+1) → ∀ n, Complete input (v.cut n) → ∀ c,
        ∃ m h, i < m ∧ CompleteReceipt v c 0 0 n m 4 h ∧
          h.token = 4 ∧ h.read = i ∧ h.pack = i ∧ h.sample = 1 ∧ 2 ≤ h.amount ∧
          (∀ j, applied v 0 0 j ≠ h.sample) ∧ (∀ f, ¬ Exact v c 0 (m+1+f)) := by
  obtain ⟨i,same,_,poll,used,_,_,gap⟩ := impossible
  exact ⟨i,same,gap,fun _ h _ done c => realMark h poll used done c⟩

#assert_proof_axioms realMark
#assert_proof_axioms persists
end Underpay
end Q1.Progress.CreditBridge.Lift
