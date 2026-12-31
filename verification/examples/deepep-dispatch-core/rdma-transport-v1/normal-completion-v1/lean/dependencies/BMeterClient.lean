import BMeter

/-! Each printed time refers to a global step. Output is in reverse
time within each side. The full union has no duplicate timestamps. -/
namespace Q1.Progress.Native.Joint.Meter
open Execute (actual localRuns)
open Potential (changes score limit excess)
variable {B : Launch} {c : D} {fuel i n : Nat}

structure Sample where
  channel : Nat
  fuel : Nat
  attempts : Nat
  complete : Bool
  finalScore : Nat
  remaining : Nat
  bound : Nat
  active : List Nat
  deriving Lean.ToJson

def measure (B : Launch) (c : D) (fuel : Nat) : Sample :=
  let a := B.slice c
  let out := run B c fuel
  let x := out.last.world.cut a
  ⟨c.val,fuel,out.last.attempts,done a out.last.world,score x,excess a x,limit a,
    (out.log.map Prod.fst).map (turn c)⟩

def horizon (B : Launch) (fuel : Nat) :=
  max 1 (max (2*(measure B 0 fuel).attempts-1) (2*(measure B 1 fuel).attempts))

theorem through (ok : (measure B c fuel).complete = true) (n) :
    Complete (B.slice c) (((actual B).channel c).cut n) ↔
      (measure B c fuel).attempts ≤ localIndex c n := by
  let a := B.slice c
  let u := localRuns B c
  have matched : ((actual B).channel c).cut n = u.cut (localIndex c n) :=
    congrArg (fun x => World.cut x a) ((alternating (Execute.started B) c).clock n)
  rw [matched]
  let p := (run B c fuel).last
  have observed := (Stream.correct u (done a) (watch a) fuel).1
  have pos : p.world = u.state p.attempts := observed.pos
  change Complete a (u.cut _) ↔ p.attempts ≤ _
  constructor
  · intro yes
    apply Nat.le_of_not_gt
    intro lt
    have on : done a (u.state (localIndex c n)) = true :=
      ((Evaluate.Probe.mk 0 _).done_iff _).mpr yes
    exact Bool.false_ne_true ((observed.earlier _ lt).symm.trans on)
  · intro le
    have final : Complete a (p.world.cut a) := ((Evaluate.Probe.mk 0 p.world).done_iff a).mp ok
    rw [pos] at final
    rw [Run.cut,u.stays (i := p.attempts) final _ le]
    exact final

theorem endAt (ok : ∀ c, (measure B c fuel).complete = true) (n : Nat) :
    End (actual B) n ↔ horizon B fuel ≤ n := by
  constructor
  · intro h
    have lo := h.done.nonempty
    have left := (through (ok 0) n).mp (h.done.complete 0)
    have right := (through (ok 1) n).mp (h.done.complete 1)
    simp only [horizon,localIndex,Fin.val_zero,Fin.val_one] at left right ⊢
    omega
  · intro le
    unfold horizon at le
    suffices h : ∀ c, Complete (B.slice c) (((actual B).channel c).cut n) from
      (completeAt (v := actual B) (n := n) rfl (by omega) h).toEnd
    intro c
    apply (through (ok c) n).mpr
    rcases two c with eq|eq
    · subst c; simp only [localIndex,Fin.val_zero]; omega
    · subst c; simp only [localIndex,Fin.val_one]; omega

theorem account (ok : (measure B c fuel).complete = true) :
    let x := measure B c fuel
    x.finalScore + 2*x.remaining = x.bound ∧ x.remaining ≤ 16 := by
  let a := B.slice c
  let u := localRuns B c
  let p := (run B c fuel).last
  have pos : p.world = u.state p.attempts :=
    (Stream.correct u (done a) (watch a) fuel).1.pos
  have final : Complete a (p.world.cut a) := ((Evaluate.Probe.mk 0 p.world).done_iff a).mp ok
  change score (p.world.cut a) + 2*excess a (p.world.cut a) = limit a ∧ excess a (p.world.cut a) ≤ 16
  rw [pos] at final ⊢
  exact Potential.finalScore (u := u) (n := p.attempts) final

theorem checked (ok : ∀ c, (measure B c fuel).complete = true) :
    let entries := (measure B 0 fuel).active ++ (measure B 1 fuel).active
    let n := horizon B fuel
    End (actual B) n ∧ (∀ j, End (actual B) j ↔ n ≤ j) ∧
      entries.Nodup ∧ List.Perm entries (changes (actual B) 0 n) ∧
      ∀ i, i ∈ entries ↔ Advance (actual B) ((actual B).offer i).channel i := by
  have endNow := (endAt ok _).mpr (Nat.le_refl _)
  have perm := measures (B := B) (fuel := fuel) ok endNow
  refine ⟨endNow,endAt ok,unique B fuel,perm,?_⟩
  intro i
  change i ∈ both B fuel ↔ _
  rw [both,List.mem_append,recorded (B := B) (fuel := fuel) (ok 0),
    recorded (B := B) (fuel := fuel) (ok 1)]
  constructor
  · rintro (a|b)
    · rw [a.effective.chosen]; exact a
    · rw [b.effective.chosen]; exact b
  · intro adv
    rcases two ((actual B).offer i).channel with h|h
    · left; rwa [h] at adv
    · right; rwa [h] at adv

#assert_proof_axioms through
#assert_proof_axioms endAt
#assert_proof_axioms account
#assert_proof_axioms checked
end Q1.Progress.Native.Joint.Meter
