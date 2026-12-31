import AHFresh

/-! An explicit upper bound in native scan attempts. During these
attempts endpoints take rest steps. This is a possible finite schedule,
not a bound on an arbitrary fair dispatcher. -/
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

namespace Recovery
variable {b : Scanner} {p : Ports} {e : D}

theorem advancing (can : Available b p) :
    let next := b.tick p (Q1.Progress.latest p)
    Good next ∨ (Available next p ∧ position next = position b + 1) := by
  intro next
  rcases can with good | ⟨r,le,active⟩
  · exact .inl (good.step _ _ (fun _ _ _ => rfl))
  cases live : b.exited with
  | true => left; left; simp [next,Scanner.tick,live]
  | false =>
    have room : b.cursor < 8 := by unfold position at le; omega
    have move : position next = position b + 1 := position_tick live room _ _
    by_cases early : position b < 2*r.val
    · exact .inr ⟨.inr ⟨r,by omega,active⟩,move⟩
    cases held : b.flags with
    | none =>
      have row : (⟨b.cursor,room⟩ : R) = r := by
        apply Fin.ext
        simp [position,held] at le early
        dsimp; omega
      left
      apply fromFree ⟨room,held⟩
      intro h l
      change (p ⟨b.cursor,h⟩).retired = false
      rw [row]; exact active
    | some f =>
      simp [position,held] at le early
      omega

theorem currentRead (init : u.state 0 = World.initial a) (can : ReadyAt u d i)
    (now : u.values i = current (u.cut i)) : ReadAt u d i := by
  constructor
  · intro s w _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [now]; rfl
  · intro s r _
    refine ⟨i,Nat.le_refl i,?_⟩
    rw [raw,now]
    exact (Nat.min_self _).symm
  intro _
  exact canClose (Available.viable can) (possible u d init i)

theorem unchanged (site : u.site i = .idle ∨ ∃ e, u.site i = .scan e) :
    (u.state (i+1)).ports d = (u.state i).ports d := by
  rw [u.next]
  rcases site with idle|⟨e,scan⟩
  · rw [idle]; rfl
  rw [scan]; rfl

theorem quietReady (le : i ≤ n) (off : ∀ j, i ≤ j → j < n → Off u d j) (before : ReadyAt u d i) :
    ReadyAt u d n := by
  induction le with
  | refl => exact before
  | @step m lo ih =>
    have step := off m lo (Nat.lt_succ_self _)
    have same := step.same.2
    have ports : (u.state (m+1)).ports d = (u.state m).ports d := by
      apply unchanged
      rcases step with idle | ⟨e,site,_⟩
      · exact .inl idle
      exact .inr ⟨e,site⟩
    rw [ReadyAt,same,ports]
    exact ih (fun j a b => off j a (by omega))

theorem currentScan (can : ReadyAt u d i) (site : u.site i = .scan d)
    (now : u.values i = current (u.cut i)) :
    Good (board u d (i+1)) ∨
      ReadyAt u d (i+1) ∧ position (board u d (i+1)) = position (board u d i) + 1 := by
  have next : board u d (i+1) =
      (board u d i).tick ((u.state i).ports d) (Q1.Progress.latest ((u.state i).ports d)) := by
    rw [board,Extra.scanStep d i site,now,scanCurrent]; rfl
  rw [ReadyAt,next,unchanged (.inr ⟨d,site⟩)]
  exact advancing can

theorem count (init : u.state 0 = World.initial a) (early : Reads u d n)
    (ready : ReadyAt u d n) (now : FreshAfter u n)
    (range : ∀ j, j < k → u.site (n+j) = .scan d) :
    Reads u d (n+k) ∧ ReadyAt u d (n+k) ∧
      (Good (board u d (n+k)) ∨ k ≤ position (board u d (n+k))) := by
  induction k with
  | zero => exact ⟨early,ready,.inr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨past,can,stage⟩ := ih (fun j lt => range j (by omega))
    have fresh := now (n+k) (by omega)
    have site := range k (Nat.lt_succ_self _)
    refine ⟨nextReads past (currentRead init can fresh),?_⟩
    have good : Good (board u d (n+k)) → Good (board u d (n+k+1)) := by
      intro ok
      rw [board,Extra.scanStep d (n+k) site,fresh,scanCurrent]
      exact ok.step _ _ (fun _ _ _ => rfl)
    rcases stage with prev | step
    · exact ⟨.inl (good prev),.inl (good prev)⟩
    rcases currentScan can site fresh with next | ⟨later,eq⟩
    · exact ⟨.inl next,.inl next⟩
    exact ⟨later,.inr (by rw [← Nat.add_assoc,eq]; omega)⟩

theorem fifteen (init : u.state 0 = World.initial a) (early : Reads u d n)
    (ready : ReadyAt u d n) (now : FreshAfter u n)
    (range : ∀ j, j < 15 → u.site (n+j) = .scan d) :
    Reads u d (n+15) ∧ Good (board u d (n+15)) := by
  obtain ⟨past,ok,last⟩ := count init early ready now range
  refine ⟨past,?_⟩
  rcases last with good | high
  · exact good
  rcases ok with good | ⟨r,le,_⟩
  · exact good
  omega

theorem scanRange (init : u.state 0 = World.initial a) (early : Reads u d n)
    (ready : ReadyAt u d n) (now : FreshAfter u n) (le : n ≤ k)
    (quiet : ∀ j, n ≤ j → j < k → Off u d j)
    (range : ∀ j, j < 15 → u.site (k+j) = .scan d) : ∀ i, ReadAt u d i := by
  have start := (quietRange le quiet early).1
  have ok := quietReady le quiet ready
  obtain ⟨past,good⟩ := fifteen init start ok (fun j hj => now j (by omega)) range
  exact good.resumeFrom init past (fun j hj => now j (by omega))

#assert_proof_axioms advancing
#assert_proof_axioms fifteen
#assert_proof_axioms scanRange
end Recovery
end Q1.Progress.CreditBridge.Lift
