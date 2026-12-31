import EVService

/-! A pending copy has a unique first service tick, keeps its exact
batch (or receipt upper bound) up to that tick, and clears just after it. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
open WireLog (cutAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000

variable {α : Type} {f : Nat → Option α} {active fires : Nat → Prop}
    {i : Nat} {x : α}

def Completes (f : Nat → Option α) (fires : Nat → Prop) (i : Nat) (x : α) (j : Nat) :=
  i ≤ j ∧ fires j ∧ f (j+1) = none ∧
    (∀ n, i ≤ n → n ≤ j → f n = some x) ∧
    ∀ n, i ≤ n → fires n → j ≤ n

theorem unique {j n : Nat} (a : Completes f fires i x j) (b : Completes f fires i x n) : j = n :=
  Nat.le_antisymm (a.2.2.2.2 _ b.1 b.2.1) (b.2.2.2.2 _ a.1 a.2.1)

theorem waiting (enabled : ∀ n, f n = some x → active n)
    (stay : ∀ n, f n = some x → ¬ fires n → f (n+1) = some x)
    (clear : ∀ n, f n = some x → fires n → f (n+1) = none)
    (offer : Weak active fires) (pending : f i = some x) :
    ∃ j, Completes f fires i x j := by
  have someTick : ∃ j, i ≤ j ∧ fires j := by
    apply Classical.byContradiction
    intro never
    apply never
    apply offer i
    intro j le
    apply enabled
    induction le with
    | refl => exact pending
    | @step n ge ih => exact stay n ih (fun fire => never ⟨n,ge,fire⟩)
  obtain ⟨t,ge,hits⟩ := someTick
  have first (u) (le : i ≤ u) :
      (∀ n, i ≤ n → n < u → ¬ fires n) ∨ (∃ j, Completes f fires i x j) := by
    induction le with
    | refl => exact .inl (fun n lt gt => (Nat.not_lt.mpr lt gt).elim)
    | @step u hu ih =>
      rcases ih with lacks | done
      · by_cases hit : fires u
        · have same (n) (a : i ≤ n) (b : n ≤ u) : f n = some x := by
            induction a with
            | refl => exact pending
            | @step k g ih => exact stay k (ih (by omega)) (lacks k g b)
          exact .inr ⟨u,hu,hit,clear u (same u hu (Nat.le_refl _)) hit,same,
            fun n a b => Nat.le_of_not_lt fun lt => lacks n a lt b⟩
        · left
          intro n a b
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|lt
          · exact e.symm ▸ hit
          exact lacks n a lt
      exact .inr done
  exact (first (t+1) (by omega)).resolve_left fun gap => gap t ge (Nat.lt_succ_self _) hits

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R}
local notation "ch" => v.channel c

def batch (x : N9.ForwarderBatch.State) : Option N9.ForwarderBatch.Batch :=
  match x.phase with
  | .waitCopy b => some b
  | _ => none

theorem ownerKeep {b} (pend : (cutAt v i).forwardCopy c d r = some b)
    (off : (ch).site i ≠ .waitCopy d r) :
    (cutAt v (i+1)).forwardCopy c d r = some b := by
  have active := (WireLog.forwardCopy_waiting_iff v i c d r).mp (by rw [pend]; rfl)
  have w : Forward.waiting (((ch).state i).endp d r).owner = true := active
  have same : (ch).site i ≠ ownerSite d r (((ch).state i).endp d r).owner := by
    simpa [ownerSite,w] using off
  change batch (((ch).state (i+1)).endp d r).owner = some b
  rw [(ch).next,ownerFrame _ _ _ _ _ _ same]
  exact pend

theorem ownerClear {b} (pend : (cutAt v i).forwardCopy c d r = some b)
    (fire : (ch).site i = .waitCopy d r) : (cutAt v (i+1)).forwardCopy c d r = none := by
  change batch (((ch).state i).endp d r).owner = some b at pend
  change batch (((ch).state (i+1)).endp d r).owner = none
  rw [(ch).next,fire]
  cases p : (((ch).state i).endp d r).owner.phase <;>
    simp [batch,p] at pend
  simp [World.advance,Site.port,Endpoint.tick,Endpoint.go,Endpoint.write,Forward.waiting,
    Forward.step,batch,p]

theorem receiverKeep {q} (pend : (cutAt v i).receiverCopy c d r = some q)
    (off : (ch).site i ≠ .finishRead d r) : (cutAt v (i+1)).receiverCopy c d r = some q := by
  change (((ch).state i).endp d r).copying = some q at pend
  have same : (ch).site i ≠ receiverSite d r (((ch).state i).endp d r).copying := by
    simpa [receiverSite,pend] using off
  change (((ch).state (i+1)).endp d r).copying = some q
  rw [(ch).next,receiverFrame _ _ _ _ _ _ same]
  exact pend

theorem receiverClear {q} (pend : (cutAt v i).receiverCopy c d r = some q)
    (fire : (ch).site i = .finishRead d r) : (cutAt v (i+1)).receiverCopy c d r = none := by
  change (((ch).state i).endp d r).copying = some q at pend
  change (((ch).state (i+1)).endp d r).copying = none
  rw [(ch).next,fire]
  simp [World.advance,Site.port,Endpoint.tick,pend]

#assert_proof_axioms unique
#assert_proof_axioms waiting
#assert_proof_axioms ownerKeep
#assert_proof_axioms ownerClear
#assert_proof_axioms receiverKeep
#assert_proof_axioms receiverClear
#print axioms waiting
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Transit
