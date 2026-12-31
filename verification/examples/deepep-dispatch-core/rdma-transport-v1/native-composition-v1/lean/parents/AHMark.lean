import AHSender

/-! The lock holder is a dense ticket. The physical bitmap update
linearizes on release. Authorization already holds at the earlier pack. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

variable {a : Input} {x y : World} {k : Site} {j : Nat}

inductive LaneStep (a : Input) (d : D) (s : S) (x : World) (k : Site) (y : World) : Prop
  | unchanged (same : (y.tx s).lane d = (x.tx s).lane d)
  | acquire (t : Nat) (hit : t ∈ a.tokens d s) (packed : (x.tx s).packed t = true)
      (site : k = .mark s t d) (free : ((x.tx s).lane d).held = none)
      (same : ((y.tx s).lane d).board = ((x.tx s).lane d).board)
      (held : ((y.tx s).lane d).held = some (a.ticket d s t))
  | release (t : Nat) (hit : t ∈ a.tokens d s) (packed : (x.tx s).packed t = true)
      (site : k = .mark s t d)
      (held : ((x.tx s).lane d).held = some (a.ticket d s t))
      (free : ((y.tx s).lane d).held = none)
      (marked : ∀ j, covered y d s j ↔ covered x d s j ∨ j = a.ticket d s t)

theorem laneStep (ok : x.Sound a) (d : D) (s : S) (k : Site) (v : Values) :
    LaneStep a d s x k (x.advance a k v) := by
  cases k with
  | start p t =>
    apply LaneStep.unchanged
    by_cases eq : p = s
    · subst p
      simp only [World.advance,Site.tx,ite_true,Tx.attempt]
      split <;> rfl
    · simp [World.advance,Site.tx,eq,Tx.attempt]
  | mark p t e =>
    by_cases src : p = s
    · subst p
      by_cases yes : t ∈ a.tokens e s ∧ (x.tx s).packed t = true
      · by_cases col : e = d
        · subst e
          let old := (x.tx s).lane d
          let ticket := a.ticket d s t
          let next := x.advance a (.mark s t d) v
          have eq : (next.tx s).lane d = old.mark ticket := by
            simp [next,old,ticket,World.advance,Site.tx,Tx.attempt,yes.1,yes.2]
          by_cases done : old.board.covers ticket
          · exact .unchanged (eq.trans (by simp [Lane.mark,done]; rfl))
          cases hold : old.held with
          | none =>
            have step : (next.tx s).lane d = {old with held := some ticket} :=
              eq.trans (by simp [Lane.mark,done,hold])
            exact .acquire t yes.1 yes.2 rfl hold (by have h := congrArg Lane.board step; exact h) (congrArg Lane.held step)
          | some j =>
            by_cases same : j = ticket
            · subst j
              have permit : (x.tx s).permit a s d ticket := ⟨t,yes.1,yes.2,rfl⟩
              obtain ⟨b,defined,_,exactly⟩ :=
                ((ok.tx s).lane d).update (ok.credit s d) ((ok.tx s).room d) permit done
              have step : (next.tx s).lane d = ⟨b,none⟩ := by
                rw [eq]
                change DeepEPWindow32.originalReport old.board ticket = some b at defined
                simp [Lane.mark,done,hold,defined]
              refine .release t yes.1 yes.2 rfl hold (congrArg Lane.held step) ?_
              intro n
              change ((next.tx s).lane d).board.covers n ↔ _
              rw [step]; exact exactly n
            exact .unchanged (eq.trans (by simp [Lane.mark,done,hold,same]; rfl))
        · exact .unchanged (by simp [World.advance,Site.tx,Tx.attempt,yes.1,yes.2,Ne.symm col])
      · exact .unchanged (by simp [World.advance,Site.tx,Tx.attempt,yes])
    · exact .unchanged (by simp [World.advance,Site.tx,Tx.attempt,src])
  | _ => exact .unchanged rfl

variable (u : Run a) (d : D) (s : S) {i n t : Nat}

theorem attempt (i : Nat) :
    LaneStep a d s (u.state i) (u.site i) (u.state (i+1)) := by
  rw [u.next]
  exact laneStep (u.sound i) d s _ _

theorem markSite (mark : Mark u d s i j) :
    ∃ t, t ∈ a.tokens d s ∧ a.ticket d s t = j ∧ u.site i = .mark s t d ∧
      ((u.state i).tx s).packed t = true ∧ (((u.state i).tx s).lane d).held = some j ∧
      (((u.state (i+1)).tx s).lane d).held = none := by
  obtain ⟨before,after⟩ := mark
  cases attempt u d s i with
  | unchanged eq => exact (before (by simpa only [covered,eq] using after)).elim
  | acquire _ _ _ _ _ eq _ => exact (before (by simpa only [covered,eq] using after)).elim
  | release t hit pack k held free marked =>
    have eq := ((marked j).mp after).resolve_left before
    exact ⟨t,hit,eq.symm,k,pack,eq ▸ held,free⟩

theorem packedMono (le : i ≤ n) (on : ((u.state i).tx s).packed t = true) :
    ((u.state n).tx s).packed t = true := by
  induction le with
  | refl => exact on
  | @step m _ ih => exact ((u.move m).jobs s).packed t ih

theorem coveredMono (le : i ≤ n) (on : covered (u.state i) d s j) :
    covered (u.state n) d s j := by
  induction le with
  | refl => exact on
  | @step m _ ih => exact (((u.move m).jobs s).lane d).marked j ih

theorem silence (hit : t ∈ a.tokens d s) (on : ((u.state i).tx s).packed t = true)
    (miss : ¬covered (u.state i) d s (a.ticket d s t)) :
    ¬Request u d s (Input.warp t) i := by
  rintro ⟨p,_,same,active,_⟩
  rcases Nat.lt_trichotomy p t with lt | eq | gt
  · have prior := (((u.sound i).tx s).admitted t on).2.1 p (List.mem_range.mpr lt) same
    exact Bool.false_ne_true (active.2.1.symm.trans prior.1)
  · subst p; exact Bool.false_ne_true (active.2.1.symm.trans on)
  · exact miss ((active.2.2 t (List.mem_range.mpr gt) same.symm).2 d hit)

theorem retained (hit : t ∈ a.tokens d s) (on : ((u.state i).tx s).packed t = true)
    (le : i ≤ n) (miss : ¬covered (u.state n) d s (a.ticket d s t)) :
    observed u d s (Input.warp t) n = observed u d s (Input.warp t) i := by
  induction le with
  | refl => rfl
  | @step m hj ih =>
    have off := mt (coveredMono u d s (Nat.le_succ m)) miss
    exact (cacheFrame u d s _ (silence u d s hit (packedMono u s hj on) off)).trans (ih off)

theorem markRoom (init : u.state 0 = World.initial a) (hit : t ∈ a.tokens d s)
    (on : ((u.state i).tx s).packed t = true)
    (miss : ¬covered (u.state i) d s (a.ticket d s t)) :
    a.ticket d s t < observed u d s (Input.warp t) i + 4 := by
  obtain ⟨p,prior,pack⟩ := packBefore u s init on
  rw [retained u d s hit pack.2 prior miss]
  exact (packSite u s pack).2.2 d hit

#assert_proof_axioms laneStep
#assert_proof_axioms markSite
#assert_proof_axioms markRoom
end Q1.Progress.CreditBridge
