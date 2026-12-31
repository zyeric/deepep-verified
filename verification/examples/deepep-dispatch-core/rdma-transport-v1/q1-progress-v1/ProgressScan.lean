import ProgressStable

namespace Q1.Progress
open CommVerify.Readers
open N9.CoordinatorWindow.Projected (WarpLane activeLane laneSource lane_source_active)

abbrev L := WarpLane
abbrev Ports := R → Port

/-- Candidate values are allowed to lag. A retirement flag cannot be
observed true before retirement. Column samples cannot come from the future. -/
structure ScanRead where
  flag : L → R → Bool
  head : L → R → Nat

def latest (p : Ports) : ScanRead :=
  ⟨fun _ r => (p r).retired,fun l r => (p r).report (laneSource l)⟩

structure Scanner where
  issued : S → Nat := fun _ => 0
  exited : Bool := false
  cursor : Nat := 0
  flags : Option (L → Bool) := none
  sample : L → Option Nat := fun _ => none

namespace Scanner

/-- The two active lanes own distinct additive words. All 32 lanes
participate in the exit vote. The scanner can hold an old partial minimum. -/
def empty (x : Scanner) := (List.finRange 32).all fun l => (x.sample l).isNone

def paid (x : Scanner) (s : S) :=
  match x.sample (activeLane s) with
  | none => x.issued s
  | some n => Credit.commitHead .minimum 2 (x.issued s) n

def finish (x : Scanner) : Scanner :=
  if x.empty then {x with exited := true} else {issued := x.paid}

def observe (x : Scanner) (p : Ports) (o : ScanRead) (r : R) : Scanner :=
  {x with flags := some (fun l => o.flag l r && (p r).retired)}

def visit (x : Scanner) (p : Ports) (o : ScanRead) (r : R) (f : L → Bool) : Scanner :=
  {x with
    cursor := x.cursor + 1
    flags := none
    sample := fun l => if f l then x.sample l else some (Credit.merge .minimum (x.sample l)
      (min (o.head l r) ((p r).report (laneSource l))))}

def tick (x : Scanner) (p : Ports) (o : ScanRead) : Scanner :=
  if x.exited then x
  else if h : x.cursor < 8 then
    match x.flags with
    | none => x.observe p o ⟨x.cursor,h⟩
    | some f => x.visit p o ⟨x.cursor,h⟩ f
  else x.finish

def view (x : Scanner) (p : Ports) (s : S) : Credit 8 where
  reported r := (p r).report s
  retired r := (p r).retired
  head := x.issued s
  cursor := x.cursor
  readingHead := false
  sample := x.sample (activeLane s)
  stopped := x.exited

structure Sound (x : Scanner) (p : Ports) (n : S → Nat) : Prop where
  columns : ∀ s, (x.view p s).Sound (n s) (fun r => (p r).report s)
  captured : ∀ f, x.flags = some f → ∀ h : x.cursor < 8,
    ∀ l, f l = true → (p ⟨x.cursor,h⟩).retired = true
  stopped : x.exited = true → ∀ r, (p r).retired = true

structure Grows (x y : Scanner) : Prop where
  issued : ∀ s, x.issued s ≤ y.issued s
  exited : x.exited = true → y.exited = true

variable {x y : Scanner} {p q : Ports} {n : S → Nat}

theorem Grows.refl (x : Scanner) : x.Grows x := ⟨fun _ => Nat.le_refl _,id⟩

theorem Sound.initial (n : S → Nat) (p : Ports)
    (cold : ∀ r, (p r).retired = false) (zero : ∀ r s, (p r).report s = 0) :
    ({} : Scanner).Sound p n := by
  refine ⟨?_,by simp,by simp⟩
  intro s
  have eq : ({} : Scanner).view p s = ({} : Credit 8) := by simp [view,cold,zero]
  rw [eq]
  simpa only [zero] using Credit.sound_initial (readers := 8) (n s)

theorem Sound.advance (v : x.Sound p n) (m : ∀ r, (p r).Grows (q r))
    (bounded : ∀ r s, (q r).report s ≤ n s)
    (ended : ∀ r, (q r).retired = true → ∀ s, (q r).report s = n s) :
    x.Sound q n := by
  refine ⟨?_,?_,fun stop r => (m r).retired (v.stopped stop r)⟩
  · intro s
    have h := (v.columns s).advance (fun r => (m r).report s) (fun r => bounded r s)
    exact ⟨h.doneBound,fun _ => Nat.le_refl _,fun r hr => ended r hr s,h.headBound,
      h.cursorBound,h.pendingBound,h.sampleBound,
      fun e r hr => (m r).retired (h.emptyScan e r hr),h.exitAtEnd⟩
  · intro f eq h l flag
    exact (m _).retired (v.captured f eq h l flag)

theorem Sound.visit (v : x.Sound p n) (o : ScanRead) (run : x.exited = false)
    (h : x.cursor < 8) {f} (held : x.flags = some f) :
    (x.visit p o ⟨x.cursor,h⟩ f).Sound p n := by
  refine ⟨?_,by simp [Scanner.visit],v.stopped⟩
  intro s
  let r : R := ⟨x.cursor,h⟩
  let l := activeLane s
  have col := v.columns s
  cases flag : f l with
  | true =>
    have on : (p r).retired = true := v.captured f held h l flag
    have edge : (x.view p s).coordinate .minimum 2 (.retired true) =
        some ((x.visit p o r f).view p s) := by
      simp [Credit.coordinate,view,Scanner.visit,run,h,show f (activeLane s) = true from flag,
        show (p ⟨x.cursor,h⟩).retired = true from on]
    exact (col.coordinate (by decide : 0 < 2) edge).1
  | false =>
    let mid := { x.view p s with readingHead := true }
    have first : (x.view p s).coordinate .minimum 2 (.retired false) = some mid := by
      simp [mid,Credit.coordinate,view,run,h]
    let value := min (o.head l r) ((p r).report s)
    have sampled : value ≤ (p r).report s := Nat.min_le_right _ _
    have second : mid.coordinate .minimum 2 (.head value) =
        some ((x.visit p o r f).view p s) := by
      simp [mid,Credit.coordinate,view,run,h,Scanner.visit,
        show f (activeLane s) = false from flag,show value ≤ (p ⟨x.cursor,h⟩).report s from sampled]
      <;> rfl
    exact ((col.coordinate (by decide : 0 < 2) first).1.coordinate
      (by decide : 0 < 2) second).1

theorem empty_iff (x : Scanner) : x.empty = true ↔ ∀ l, x.sample l = none := by
  simp [empty,List.all_eq_true]

theorem Sound.finish (v : x.Sound p n) (run : x.exited = false)
    (last : ¬ x.cursor < 8) :
    x.finish.Sound p n ∧ x.Grows x.finish := by
  have cursor : x.cursor ≤ 8 := (v.columns 0).cursorBound
  have eq : x.cursor = 8 := by omega
  unfold Scanner.finish
  split
  · rename_i empty
    have all := (empty_iff x).mp empty
    have retired (r : R) : (p r).retired = true :=
      (v.columns 0).emptyScan (all (activeLane 0)) r (by change r.val < x.cursor; omega)
    refine ⟨⟨?_,v.captured,fun _ => retired⟩,⟨fun _ => Nat.le_refl _,fun _ => rfl⟩⟩
    intro s
    have edge : (x.view p s).coordinate .minimum 2 .finish =
        some (({x with exited := true} : Scanner).view p s) := by
      simp [Credit.coordinate,view,run,eq,all]
    exact ((v.columns s).coordinate (by decide : 0 < 2) edge).1
  · have each (s) :
        (({issued := x.paid} : Scanner).view p s).Sound (n s) (fun r => (p r).report s) ∧
        x.issued s ≤ x.paid s := by
      have prev := v.columns s
      cases seen : x.sample (activeLane s) with
      | none =>
        have same : x.paid s = x.issued s := by simp [paid,seen]
        refine ⟨⟨prev.doneBound,prev.reportBound,prev.retiredAtEnd,?_,Nat.zero_le _,
          by simp [view],by simp [view],?_,by simp [view]⟩,Nat.le_of_eq same.symm⟩
        · intro r; change x.paid s ≤ _; rw [same]; exact prev.headBound r
        · intro _ r hr; exact False.elim (Nat.not_lt_zero _ hr)
      | some m =>
        have edge : (x.view p s).coordinate .minimum 2 .finish =
            some (({issued := x.paid} : Scanner).view p s) := by
          simp [Credit.coordinate,view,run,eq,seen,paid]
        exact prev.coordinate (by decide : 0 < 2) edge
    exact ⟨⟨fun s => (each s).1,by simp,by simp⟩,
      ⟨fun s => (each s).2,fun e => (Bool.false_ne_true (run.symm.trans e)).elim⟩⟩

theorem Sound.step (v : x.Sound p n) (o : ScanRead) :
    (x.tick p o).Sound p n ∧ x.Grows (x.tick p o) := by
  unfold tick
  split
  · exact ⟨v,Grows.refl _⟩
  · rename_i running
    have run := Bool.eq_false_iff.mpr running
    split
    · rename_i h
      cases held : x.flags with
      | none =>
        refine ⟨⟨v.columns,?_,v.stopped⟩,⟨fun _ => Nat.le_refl _,id⟩⟩
        intro f eq _ l flag
        obtain rfl := Option.some.inj eq
        exact (Bool.and_eq_true _ _ |>.mp flag).2
      | some f => exact ⟨v.visit o run h held,⟨fun _ => Nat.le_refl _,id⟩⟩
    · exact v.finish run (by assumption)

#assert_proof_axioms Sound.step
#assert_proof_axioms Sound.advance
end Scanner
end Q1.Progress
