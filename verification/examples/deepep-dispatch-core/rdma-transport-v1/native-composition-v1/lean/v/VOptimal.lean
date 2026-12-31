import VMetric
import VLocal

namespace Q1.Progress.Viability
open CreditBridge CreditBridge.Lift
variable {a : Input} {u v : Run a} {m : Mode} {d : D} {i j k n : Nat}

theorem earlierWithin (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (now : m = .fresh → Now u i)
    (later : Within m (board u d (i+1)) ((u.state (i+1)).ports d) k) :
    Within m (board u d i) ((u.state i).ports d) (k+1) := by
  unfold board at later ⊢
  by_cases site : u.site i = .scan d
  · rw [scanAt site,scanPorts site] at later
    apply scanWithin (((u.sound i).scan d).columns 0).cursorBound
      (possible _ _ init _) _ (ok.exit site) later
    intro f r ret l
    rw [show u.values i = _ from now f,scanCurrent]
    exact ret
  · rw [scanStable site] at later
    exact shiftWithin (fun _ => rfl) ⟨Nat.le_refl _,Nat.le_succ _⟩
      (fun r => ((u.mono i).port d r).retired) later

theorem costLower (init : u.state 0 = World.initial a) (same : Same u v n)
    (le : n ≤ j) (fresh : m = .fresh → ∀ t, n ≤ t → t < j → Now v t)
    (ok : Reads v d j) (endAligned : Compatible (board v d j)) :
    Viable m u d n ∧ n + (repair m (u.state n) d).length ≤ j := by
  have cold := same.1.symm.trans init
  have go : ∀ k t, n ≤ t → t+k = j →
      Within m (board v d t) ((v.state t).ports d) k := by
    intro length
    induction length with
    | zero =>
      intro t _ eq
      have e : t = j := eq
      subst t
      exact .inl ((aligned_iff _).mpr endAligned)
    | succ length ih =>
      intro t lo eq
      have ht : t < j := by omega
      exact earlierWithin cold (ok t ht) (fun f => fresh f t lo ht)
        (ih (t+1) (by omega) (by omega))
  have h := go (j-n) n (Nat.le_refl _) (by omega)
  unfold board at h
  rw [←same.state (Nat.le_refl n)] at h
  obtain ⟨prepared,sz⟩ := (cost_iff _ d _ _ _).mp h
  exact ⟨⟨same.symm.reads cold (fun i lt => ok i (by omega)),prepared⟩,
    by unfold repair; omega⟩

theorem optimal (init : u.state 0 = World.initial a) (m d n k) :
    Viable m u d n ∧ (repair m (u.state n) d).length ≤ k ↔
    ∃ v : Run a, Success m u v d n ∧ Compatible (board v d (n+k)) := by
  constructor
  · rintro ⟨h,le⟩
    obtain ⟨ok,_,latest,_⟩ := construct init h
    exact ⟨_,ok,compatibleAfter ((aligned_iff _).mp (alignedStage init h).result)
      latest (Nat.add_le_add_left le _)⟩
  · rintro ⟨v,h,ready⟩
    obtain ⟨s⟩ := (h.streams 0).1
    have now : m = .fresh → ∀ t, n ≤ t → t < n+k → Now v t := by
      rintro rfl t le _
      exact h.policy t le
    obtain ⟨can,cost⟩ := costLower init h.same (Nat.le_add_right n k) now
      (s.point (n+k)).paired.reads ready
    exact ⟨can,by omega⟩

#assert_proof_axioms costLower
#assert_proof_axioms optimal
end Q1.Progress.Viability
