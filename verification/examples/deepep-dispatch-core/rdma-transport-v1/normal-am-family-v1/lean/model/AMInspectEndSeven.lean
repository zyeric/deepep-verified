import AMInspectEndPeer
import AMInspectEndCo
import AMJoinClient

/-! On channel one of the seven-token run, every ticket really has
a skipped reader 0 and a selected reader 1. The selected reader's
check follows the same writer as the skipped reader's check. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting Event load)
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 33000000

local notation "client" => Independent.good
variable {m : Nat} {h : Provider client m} {done : Independent.good.Finished m}
    {z : Supplied Independent.payload Independent.fits h done}
    {p : Posting client} {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {j : Nat}

structure MixedReaders (z : Supplied Independent.payload Independent.fits h done)
    (p : Posting client) (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (j : Nat) (x : Checks p) : Prop where
  key : CheckKey x 0 1 0 0 j
  value : Y.readValue (.inr x) = 2
  inactive : ∀ y, ¬ Decision p m x.val y
  pair : ∃ t send land i close report,
    CheckRecord z p (guarded Independent.payload h.cold p m) (witness z p) F Y
      x 0 1 0 0 j t send land i close report ∧
    Native.Skips (Independent.good.channel 1) 0 0 0 close j ∧
    ∃ a : Visit client 0 m,
      SharedProbe z p (guarded Independent.payload h.cold p m) (witness z p) F Y
        x 0 1 0 j t send land 1 a ∧
      x ≠ probe a p ∧ i ≠ a.clock.inspect ∧
      (∀ f, Decision p m (probe a p).val (load p a.issue f)) ∧ Life z p F Y a

theorem mixedAt (fixed0 : OnGraph z) (joined0 : Unified z p F Y) (hi : j < 5) :
    ∃ x : Checks p, MixedReaders z p F Y j x := by
  have high : j < (Independent.B.slice 1).total 0 0 :=
    Nat.lt_of_lt_of_eq hi Independent.shape.2.2.2.2.1.symm
  obtain ⟨x,_,t,send,land,i,close,report,rec0⟩ :=
    byReader joined0.actual fixed0 joined0.binds joined0.run high 0
  have mask : Y.readValue (.inr x) = 2 := rec0.mask
  have off : (Y.readValue (.inr x)).testBit (0 : R).val = false := by
    rw [mask]
    decide
  obtain ⟨r',a,peer,_,diff,time,skip,none,all⟩ :=
    skipHasPeer joined0.actual fixed0 joined0.binds joined0.run rec0 off
  have only : ∀ r : R, (2 : Nat).testBit r.val = true → r = 1 := by decide +kernel
  have selected := peer.selected
  rw [← peer.value,mask] at selected
  have eq := only r' selected
  subst r'
  exact ⟨x,rec0.key,mask,none,t,send,land,i,close,report,rec0,skip,a,peer,diff,time,all,
    joined0.visits 0 a⟩

#assert_proof_axioms mixedAt
#print axioms mixedAt
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
