import AHMinReceipt

/-! At the deciding vote, retaining just the sampled minimum at the
next cut already rules out every substitute head value, even on an
unspecified row and with any number of silent steps on this column. -/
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

namespace Three
open Trial (five input)
open NativeVote (Receipt CompleteReceipt Row)
variable {baseRun v' : Run input} {origin poll charge : Nat}
theorem atPoll (edge : Step g x (.coord (.head r k)) y) :
    r.val = x.book.cell.cursor ∧ k ∈ x.book.seen r ∧
      y.book.cell.sample = some (Credit.merge .minimum x.book.cell.sample k) := by
  cases edge with
  | coord scan =>
    simp only [ForwardCredit.Scan,ForwardCredit.Poll.action,History.tick] at scan
    split at scan
    · rename_i guard
      obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp scan
      refine ⟨guard.1,guard.2,?_⟩
      simp only [Credit.coordinate] at e
      repeat first | split at e | contradiction
      all_goals cases e <;> rfl
    contradiction

theorem PassAt.carry (p : PassAt baseRun n) (old : Coupled baseRun c 0 (n+15) v fs) :
    (v.input 0).book.cell.cursor = 7 ∧ (v.input 0).book.cell.sample = some 4 := by
  have align := (old.snapshot.sources 0).scanner
  have prior : (baseRun.state (n+15)).scan 0 = cycleAt 15 := p.state _ (Nat.le_refl _)
  rw [prior] at align
  exact ⟨align.cursor,align.sample⟩

theorem PassAt.noSubstitute (p : PassAt baseRun n) (old : Coupled baseRun c 0 (n+15) v fs)
    (steps : Segment input c 0 v t xs)
    (synced : (t.input 0).book.cell.sample = (board baseRun 0 (n+16)).sample (activeLane 0)) :
    labels 0 xs ≠ [] ∧ ∀ row value, labels 0 xs ≠ [.head row value] := by
  rw [p.next.2.2.2] at synced
  obtain ⟨pos,prior⟩ := p.carry old
  constructor
  · intro same
    obtain ⟨j,endAt⟩ := noAction old.path steps same
    rw [endAt] at synced
    change (v.input 0).book.cell.sample = some 3 at synced
    rw [prior] at synced; contradiction
  intro row value replaced
  obtain ⟨j,act,after,z,fire,tag,endAt⟩ := sole old.path steps replaced
  rw [asHead tag] at fire
  obtain ⟨location,mem,saved⟩ := atPoll fire
  have atSeven : row = 7 := Fin.ext (location.trans pos)
  rw [endAt] at synced
  change after.book.cell.sample = some 3 at synced
  have bound : some (min 4 value) = some 3 := by
    change after.book.cell.sample = some (Credit.merge .minimum (v.input 0).book.cell.sample value) at saved
    rw [prior] at saved
    exact saved.symm.trans synced
  have three : value = 3 := by have h := Option.some.inj bound; omega
  obtain ⟨i,_,paid⟩ := (old.only 0).reports row value mem
  rw [atSeven,three] at paid
  exact p.absent i paid

#assert_proof_axioms PassAt.noSubstitute
#print axioms PassAt.noSubstitute
end Three
end Q1.Progress.CreditBridge.Lift
