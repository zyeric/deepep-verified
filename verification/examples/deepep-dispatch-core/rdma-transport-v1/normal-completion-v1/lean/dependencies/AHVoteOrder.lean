import AHAllOld

/-! Native votes are unique within an actual scanner pass, even if
the observed amount is strictly between two stores. The effective
cursor advances exactly on the flag that skips a retired row or on
the separate head read. -/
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

namespace NativeVote
variable {b : Scanner} {p : Ports} {o : ScanRead} {amount : Nat} {r' : R}

theorem advanceCursor (s : S) (p o) (room : b.cursor < 8) :
    cursor b s ≤ cursor (b.tick p o) s := by
  cases stop : b.exited with
  | true => simp [Scanner.tick,stop]
  | false =>
    cases held : b.flags with
    | none =>
      simp only [Scanner.tick,stop,Bool.false_eq_true,↓reduceIte,dite_eq_left room,held,
        Scanner.observe,cursor]
      split <;> omega
    | some f =>
      simp only [Scanner.tick,stop,Bool.false_eq_true,↓reduceIte,dite_eq_left room,held,
        Scanner.visit,cursor]
      split <;> omega

theorem forward (s : S) (le : i ≤ n) (openPass : Since u d i n) :
    cursor (board u d i) s ≤ cursor (board u d n) s := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step m lo ih =>
    have earlier := ih (fun j a b => openPass j a (by omega))
    apply Nat.le_trans earlier
    change cursor (board u d m) s ≤ cursor (board u d (m+1)) s
    unfold board
    by_cases site : u.site m = .scan d
    · rw [Extra.scanStep d m site]
      exact advanceCursor _ _ _ (openPass m lo (Nat.lt_succ_self _) site)
    rw [Extra.scanFrame d m site]
    exact Nat.le_refl _

theorem counted (vote : RangeVote u d s r i amount) :
    cursor (board u d i) s = r.val ∧ cursor (board u d (i+1)) s = r.val+1 := by
  obtain ⟨site,whereAt,_,how⟩ := vote
  have room : (board u d i).cursor < 8 := by rw [whereAt]; exact r.isLt
  have edge : board u d (i+1) = (board u d i).tick ((u.state i).ports d)
      (scanRead (u.values i) d) := Extra.scanStep d i site
  rw [edge]
  have index : (⟨(board u d i).cursor,room⟩ : R) = r := Fin.ext whereAt
  have row : ((u.state i).scan d).cursor < 8 := room
  cases live : ((u.state i).scan d).exited with
  | true =>
    rcases how with ⟨ask,_⟩|⟨ask,_⟩ <;> simp [World.asks,site,live] at ask
  | false =>
    simp only [Scanner.tick,show (board u d i).exited = false from live,
      Bool.false_eq_true,↓reduceIte,room,index]
    cases held : ((u.state i).scan d).flags with
    | none =>
      rcases how with ⟨_,read,retired⟩|⟨ask,_⟩
      · simp [cursor,show (board u d i).flags = none from held,Scanner.observe,scanRead,read,retired,whereAt]
      simp [World.asks,site,live,row,held] at ask
    | some f =>
      rcases how with ⟨ask,_⟩|⟨ask,_⟩
      · cases skip : f (activeLane s) <;> simp [World.asks,site,live,row,held,skip] at ask
      have read : f (activeLane s) = false := by
        cases skip : f (activeLane s)
        · rfl
        simp [World.asks,site,live,row,held,skip] at ask
      simp [cursor,show (board u d i).flags = some f from held,Scanner.visit,read,whereAt]

theorem ordered (first : RangeVote u d s r i amount) (next : RangeVote u d s r' j k)
    (openPass : Since u d i n) (endAt : j < n) (lt : i < j) : r.val < r'.val := by
  have le := forward s (u := u) (d := d) (i := i+1) (n := j) lt
    (fun z lo hi => openPass z (by omega) (by omega))
  rw [(counted first).2,(counted next).1] at le
  exact le

theorem rankIff (first : RangeVote u d s r i amount) (second : RangeVote u d s r' j k)
    (a : Since u d i n) (b : Since u d j n) (hi : i < n) (hj : j < n) :
    (i < j ↔ r.val < r'.val) ∧ (i = j ↔ r = r') := by
  have f := ordered first second a hj
  have g := ordered second first b hi
  have same : i = j → r.val = r'.val := by
    intro eq; subst j
    exact first.2.1.symm.trans second.2.1
  refine ⟨⟨f,?_⟩,⟨fun eq => Fin.ext (same eq),?_⟩⟩
  · intro lt
    rcases Nat.lt_trichotomy i j with p|p|p
    · exact p
    · have := same p; omega
    have := g p; omega
  rintro rfl
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => Nat.lt_irrefl _ (g h))
    (Nat.le_of_not_gt fun h => Nat.lt_irrefl _ (f h))

#assert_proof_axioms counted
#assert_proof_axioms rankIff
end NativeVote
end Q1.Progress.CreditBridge.Lift
