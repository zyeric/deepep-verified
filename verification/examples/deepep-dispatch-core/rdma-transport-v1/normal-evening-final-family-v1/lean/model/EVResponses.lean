import EVRouting

/-! The service witness and the recorded visit agree on the FIRST
future service tick. No fairness premise on a prospective prefix. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

open WireLog (cutAt)
open Transit (Completes)
open N9.ForwarderBatch (Batch)
variable (x : Visit v d m)
local notation "ch" => x.row.item.point.channel
local notation "rank0" => x.row.r
local notation "idx" => x.row.item.point.index
local notation "src" => x.row.item.source
local notation "q0" => x.row.item.ticket
local notation "route0" => v.channel ch

def Outgoing (x : Visit v d m) (k j : Nat) :=
  ∃ b : Batch, b.source = x.row.item.source ∧ b.ordinal = x.row.item.ticket ∧
    Completes (fun n => (cutAt v n).forwardCopy x.row.item.point.channel d x.row.r)
      (fun n => (v.channel x.row.item.point.channel).site n = .waitCopy d x.row.r) k b j

def Incoming (x : Visit v d m) (k j : Nat) :=
  ReceiverDue (cutAt v k) x.row.item.point.channel d x.row.r x.row.item.point.index ∧
    Completes (fun n => (cutAt v n).receiverCopy x.row.item.point.channel d x.row.r)
      (fun n => (v.channel x.row.item.point.channel).site n = .finishRead d x.row.r)
      k (receiptEnd x) j

theorem outgoing_iff (service : Transit.Copied v ch) (k j : Nat) :
    Outgoing x k j ↔ x.clock.copy < k ∧ k ≤ x.clock.wait ∧ j = x.clock.wait := by
  have closes {b : Batch} (due : ForwardDue (cutAt v k) ch d rank0 src q0)
      {l} (ends : Completes (fun n => (cutAt v n).forwardCopy ch d rank0)
        (fun n => (route0).site n = .waitCopy d rank0) k b l) : l = x.clock.wait := by
    have range := (forwardInterval x k).mp due
    have le := ends.2.2.2.2 _ range.2 (CreditBridge.waitAt route0 d src rank0 x.line.path.wait)
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro early
    obtain ⟨b',pending,_⟩ := (forwardInterval x (l+1)).mpr ⟨Nat.lt_trans (Nat.lt_of_lt_of_le range.1 ends.1) (Nat.lt_succ_self _),early⟩
    cases ends.2.2.1.symm.trans pending
  constructor
  · rintro ⟨b,same,pos,done0⟩
    have active := done0.2.2.2.1 k (Nat.le_refl _) done0.1
    have due : ForwardDue (cutAt v k) ch d rank0 src q0 := ⟨b,active,same,pos⟩
    obtain ⟨lo,hi⟩ := (forwardInterval x k).mp due
    exact ⟨lo,hi,closes due done0⟩
  rintro ⟨lo,hi,rfl⟩
  have due := (forwardInterval x k).mpr ⟨lo,hi⟩
  obtain ⟨b,active,same,pos⟩ := due
  obtain ⟨l,ends⟩ := (service k d rank0).1 b active
  have eq := closes ⟨b,active,same,pos⟩ ends
  subst l
  exact ⟨b,same,pos,ends⟩

theorem incoming_iff (service : Transit.Copied v ch) (k j : Nat) :
    Incoming x k j ↔ x.clock.read < k ∧ k ≤ x.clock.finish ∧ j = x.clock.finish := by
  have closes {l} (due : ReceiverDue (cutAt v k) ch d rank0 idx)
      (ends : Completes (fun n => (cutAt v n).receiverCopy ch d rank0)
        (fun n => (route0).site n = .finishRead d rank0) k (receiptEnd x) l) :
      l = x.clock.finish := by
    have range := (receiverInterval x k).mp due
    have le := ends.2.2.2.2 _ range.2 x.line.path.finishSite
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro early
    obtain ⟨_,q,pending,_⟩ := (receiverInterval x (l+1)).mpr ⟨Nat.lt_trans (Nat.lt_of_lt_of_le range.1 ends.1) (Nat.lt_succ_self _),early⟩
    cases ends.2.2.1.symm.trans pending
  constructor
  · rintro ⟨due,done0⟩
    obtain ⟨lo,hi⟩ := (receiverInterval x k).mp due
    exact ⟨lo,hi,closes due done0⟩
  rintro ⟨lo,hi,rfl⟩
  have due := (receiverInterval x k).mpr ⟨lo,hi⟩
  obtain ⟨l,ends⟩ := (service k d rank0).2 _ (receiverDuty x due).2.1
  have eq := closes due ends
  subst l
  exact ⟨due,ends⟩

#assert_proof_axioms outgoing_iff
#assert_proof_axioms incoming_iff
#print axioms incoming_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
