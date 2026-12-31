import ScanCondition

/-! On a fixed cut, prove recurrent local checkpoints by induction over
rows. The witness for a response may be in a later pass. The proof never
assumes that a scan will be attempted to completion. -/
namespace Q1.Progress.Extra
open Checkpoint
open N9.CoordinatorWindow.Projected (activeLane lane_source_active)

variable {a : Input} {u : Run a} {n : Nat} {d : D}
namespace Plateau

structure Running (u : Run a) (n : Nat) (d : D) extends Plateau u n where
  offer : u.Offered (.scan d)
  live : (u.cut n).exited d = false

namespace Running
variable (h : Running u n d)
include h

theorem returnTo (p : Scanner → Prop) (again : Often (atBoard u d p)) :
    Often (SameTry u (.scan d) (atBoard u d p)) := by
  intro t
  obtain ⟨i,late,ok⟩ := again (max t n)
  have scheduled := h.offer i (fun j hj => h.toPlateau.openAt d h.live j (by omega))
  obtain ⟨j,step,hit,same⟩ := firstVisit (fun j => (u.state j).scan d)
      (fun j => u.site j = .scan d) (scanFrame d) scheduled
  exact ⟨j,by omega,hit,by unfold atBoard; rw [same]; exact ok⟩

omit h in
theorem after {p q : Scanner → Prop} {test : Nat → Prop}
    (attempts : Often (fun i => SameTry u (.scan d) (atBoard u d p) i ∧ test i))
    (step : ∀ i, n ≤ i → p ((u.state i).scan d) → test i →
      q (((u.state i).scan d).tick ((u.state i).ports d) (scanRead (u.values i) d))) :
    Often (atBoard u d q) := by
  intro t
  obtain ⟨i,hi,⟨site,pre⟩,load⟩ := attempts (max t n)
  refine ⟨i+1,by omega,?_⟩
  unfold atBoard
  rw [scanStep d i site]
  exact step i (by omega) pre load

theorem advance {p q : Scanner → Prop} (seen : Often (atBoard u d p))
    (step : ∀ i, n ≤ i → p ((u.state i).scan d) →
      q (((u.state i).scan d).tick ((u.state i).ports d) (scanRead (u.values i) d))) :
    Often (atBoard u d q) :=
  after (n := n) (test := AnyTime) ((h.returnTo p seen).weaken fun _ e => ⟨e,trivial⟩)
    fun i hi pre _ => step i hi pre

theorem voted (all : ∀ r, ((u.cut n).port d r).retired = true)
    (loads : FlagReads u d) (k) (bound : k ≤ 8) :
    Often (atBoard u d (fun x => StartRow k x ∧ x.empty = true)) := by
  induction k with
  | zero =>
    have cold : Often (fun i => (u.state i).scan d = blank (u.cut n) d) :=
      h.toPlateau.wraps d h.live h.offer
    apply cold.weaken
    intro i e
    unfold atBoard
    rw [e]
    exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  | succ k ih =>
    let r : R := ⟨k,by omega⟩
    have looking := h.returnTo (Vote r) (ih (by omega))
    have kept : Often (atBoard u d (Skips r)) := by
      apply after (n := n) (loads r looking)
      intro i late pre obs
      have retired : ((u.state i).ports d r).retired = true := by
        rw [h.toPlateau.ports d i late]; exact all r
      apply acceptFlag pre retired
      intro l
      have localNow : u.values i (.retired d r) l = 1 :=
        (obs l).trans (congrArg Bool.toNat retired)
      simp [scanRead,localNow]
    exact h.advance kept fun _ _ pre => ignoreFlag pre

theorem paid (s : S) (all : ∀ r, ((u.cut n).port d r).retired = false)
    (high : ∀ r, ((u.cut n).link d s).issued + 2 ≤ ((u.cut n).port d r).report s)
    (loads : ColumnReads u d s) (k) (bound : k < 8) :
    Often (atBoard u d (fun x => StartRow (k+1) x ∧ High s x)) := by
  have iterate (j) (hj : j < 8) (seen : Often (atBoard u d
      (fun x => StartRow j x ∧ Possible s x))) :
      Often (atBoard u d (fun x => StartRow (j+1) x ∧ High s x)) := by
    let r : R := ⟨j,hj⟩
    have reading : Often (atBoard u d (Report r s)) := by
      apply h.advance seen
      intro i late pre
      apply mustRead pre.1 pre.2
      rw [h.toPlateau.ports d i late]; exact all r
    apply after (n := n) (loads r (h.returnTo _ reading))
    intro i late pre result
    have enough : ((u.cut i).link d s).issued + 2 ≤ ((u.cut i).port d r).report s := by
      rw [h.same i late]; exact high r
    apply record pre enough
    unfold observed at result
    rw [Nat.min_eq_left enough] at result
    simp only [scanRead,lane_source_active]
    exact result
  apply iterate k bound
  induction k with
  | zero =>
    have cold : Often (fun i => (u.state i).scan d = blank (u.cut n) d) :=
      h.toPlateau.wraps d h.live h.offer
    apply cold.weaken
    intro i e
    unfold atBoard
    rw [e]
    exact ⟨⟨rfl,rfl,rfl⟩,.inl rfl⟩
  | succ k ih =>
    have last := iterate k (by omega) (ih (by omega))
    exact last.weaken fun _ e => ⟨e.1,.inr e.2⟩

theorem cannotIgnore (all : ∀ r, ((u.cut n).port d r).retired = true)
    (loads : FlagReads u d) : False := by
  obtain ⟨i,hi,hit,row,empty⟩ := h.returnTo _ (h.voted all loads 8 (Nat.le_refl _)) n
  have bad := h.toPlateau.openAt d h.live (i+1) (by omega)
  rw [scanStep d i hit,leave row empty] at bad
  contradiction

theorem cannotOmit (s : S) (all : ∀ r, ((u.cut n).port d r).retired = false)
    (high : ∀ r, ((u.cut n).link d s).issued + 2 ≤ ((u.cut n).port d r).report s)
    (loads : ColumnReads u d s) : False := by
  obtain ⟨i,hi,hit,row,enough⟩ := h.returnTo _ (h.paid s all high loads 7 (by decide)) n
  have eq : ((u.state i).scan d).issued s = ((u.state (i+1)).scan d).issued s :=
    congrArg (fun q => (q.link d s).issued) ((h.same i hi).trans (h.same (i+1) (by omega)).symm)
  rw [scanStep d i hit] at eq
  exact Nat.ne_of_lt (pay row enough) eq

end Running

theorem blockExit (h : Plateau u n) (supply : u.Schedules (.exit d))
    (loads : FlagReads u d) : ¬ Ready a (u.cut n) (.exit d) :=
  fun en => Running.cannotIgnore ⟨h,supply _ (by simp [Work.uses]),en.1⟩ en.2 loads

theorem blockIssue (h : Plateau u n) {s : S} (supply : u.Schedules (.issue d s))
    (loads : ColumnReads u d s) : ¬ Ready a (u.cut n) (.issue d s) := by
  rintro ⟨pending,enough,caught⟩
  obtain ⟨live,rows⟩ := waitingLive (u.valid n) pending
  apply Running.cannotOmit ⟨h,supply _ (by simp [Work.uses]),live⟩ s rows _ loads
  intro r; rw [caught]; exact enough

end Plateau
#assert_proof_axioms Plateau.Running.voted
#assert_proof_axioms Plateau.Running.paid
#assert_proof_axioms Plateau.blockExit
#assert_proof_axioms Plateau.blockIssue
end Q1.Progress.Extra
