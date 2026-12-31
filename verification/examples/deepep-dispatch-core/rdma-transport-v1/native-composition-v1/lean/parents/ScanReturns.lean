import LocalReturns

/-! The first, potentially stale partial pass is drained with no fresh
read hypothesis at all. Progress of the cursor is independent of values. -/
namespace Q1.Progress.Extra

variable {a : Input} {u : Run a} {n : Nat}

def left (b : Scanner) := 2 * (8 - b.cursor) + if b.flags.isSome then 0 else 1

theorem cursor {x : Scanner} (live : x.exited = false) (within : x.cursor < 8)
    (p o) : left (x.tick p o) < left x := by
  cases e : x.flags <;> simp [left,Scanner.tick,live,e,within,Scanner.observe,Scanner.visit] <;>
    omega

theorem scanFrame (d : D) (i : Nat) (other : u.site i ≠ .scan d) :
    (u.state (i+1)).scan d = (u.state i).scan d := by
  rw [u.next]
  simp [World.advance,other]

theorem scanStep (d : D) (i : Nat) (site : u.site i = .scan d) :
    (u.state (i+1)).scan d =
      ((u.state i).scan d).tick ((u.state i).ports d) (scanRead (u.values i) d) := by
  rw [u.next,site]
  simp only [World.advance,ite_true]

def blank (q : Cut) (d : D) : Scanner := {issued := fun s => (q.link d s).issued}

namespace Plateau
variable (h : Plateau u n)
include h

theorem openAt (d : D) (live : (u.cut n).exited d = false) (i) (hi : n ≤ i) :
    ((u.state i).scan d).exited = false :=
  (congrArg (fun q => q.exited d) (h.same i hi)).trans live

theorem wraps (d : D) (live : (u.cut n).exited d = false)
    (offer : u.Offered (.scan d)) :
    Recurs (fun i => (u.state i).scan d) (blank (u.cut n) d) := by
  have next (i) (hi : n ≤ i) :
      ∃ j, i ≤ j ∧ u.site j = .scan d ∧ (u.state j).scan d = (u.state i).scan d :=
    firstVisit (fun j => (u.state j).scan d) (fun j => u.site j = .scan d)
      (scanFrame d) (offer i (fun j hj => h.openAt d live j (Nat.le_trans hi hj)))
  have later (fuel : Nat) : ∀ i, n ≤ i → left ((u.state i).scan d) ≤ fuel →
      ∃ l, i ≤ l ∧ (u.state l).scan d = blank (u.cut n) d := by
    induction fuel using Nat.strongRecOn with
    | ind f ih =>
      intro i hi bound
      obtain ⟨j,late,hit,same⟩ := next i hi
      have old := h.openAt d live j (by omega)
      have new := h.openAt d live (j+1) (by omega)
      have step := scanStep d j hit
      by_cases inside : ((u.state j).scan d).cursor < 8
      · have smaller : left ((u.state (j+1)).scan d) < f := by
          rw [step]
          have room : left ((u.state j).scan d) ≤ f := same.symm ▸ bound
          exact Nat.lt_of_lt_of_le (cursor old inside _ _) room
        obtain ⟨l,le,eq⟩ := ih _ smaller (j+1) (by omega) (Nat.le_refl _)
        exact ⟨l,by omega,eq⟩
      · have fixed : ((u.state (j+1)).scan d).issued = (blank (u.cut n) d).issued :=
          funext fun s => congrArg (fun q => (q.link d s).issued)
            (h.same (j+1) (by omega))
        simp only [Scanner.tick,old,Bool.false_eq_true,ite_false,dite_eq_right inside,Scanner.finish] at step
        split at step
        · rw [step] at new; contradiction
        · rw [step] at fixed
          refine ⟨j+1,by omega,?_⟩
          rw [step]
          exact congrArg (fun z => ({issued := z} : Scanner)) fixed
  intro t
  obtain ⟨l,lt,eq⟩ := later _ (max t n) (by omega) (Nat.le_refl _)
  exact ⟨l,by omega,eq⟩

theorem scanOrbit (d) (live : (u.cut n).exited d = false)
    (service : u.Offered (.scan d))
    (read : ∀ b, Response u (.scan d) (fun i => (u.state i).scan d = b) (ExactAt u)) :
    Scanner.Orbit ((u.cut n).port d) (Recurs (fun i => (u.state i).scan d)) := by
  have running (x) (hx : Recurs (fun i => (u.state i).scan d) x) : x.exited = false := by
    obtain ⟨i,hi,rfl⟩ := hx n
    exact h.openAt d live i hi
  refine ⟨⟨_,h.wraps d live service⟩,running,?_⟩
  intro x hx t
  have visits : Often (SameTry u (.scan d) (fun i => (u.state i).scan d = x)) :=
    scheduledAgain hx service (fun i e => (congrArg Scanner.exited e).trans (running x hx))
      (fun i _ => scanFrame d i)
  obtain ⟨j,hj,⟨site,same⟩,fresh⟩ := read _ visits (max n t)
  refine ⟨j+1,by omega,?_⟩
  dsimp only
  unfold ExactAt at fresh
  rw [scanStep d j site,fresh,scanCurrent,h.ports d j (by omega),same,h.same j (by omega)]

theorem noIssue (d s) (schedule : u.Schedules (.issue d s))
    (read : ∀ b, Response u (.scan d) (fun i => (u.state i).scan d = b) (ExactAt u)) :
    ¬ Ready a (u.cut n) (.issue d s) := by
  rintro ⟨pending,enough,caught⟩
  obtain ⟨openScan,live⟩ := waitingLive (u.valid n) pending
  apply (h.scanOrbit d openScan (schedule _ (by simp [Work.uses])) read).issue s _ _ _ live
    caught enough
  intro x hx
  obtain ⟨i,hi,rfl⟩ := hx n
  exact congrArg (fun q => (q.link d s).issued) (h.same i hi)

theorem noExit (d) (schedule : u.Schedules (.exit d))
    (read : ∀ b, Response u (.scan d) (fun i => (u.state i).scan d = b) (ExactAt u)) :
    ¬ Ready a (u.cut n) (.exit d) :=
  fun en => (h.scanOrbit d en.1 (schedule _ (by simp [Work.uses])) read).exit en.2

end Plateau

#assert_proof_axioms cursor
#assert_proof_axioms Plateau.wraps
#assert_proof_axioms Plateau.scanOrbit
#assert_proof_axioms Plateau.noIssue
#assert_proof_axioms Plateau.noExit
end Q1.Progress.Extra
