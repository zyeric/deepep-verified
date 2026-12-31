import BClock

/-! The two authors' event witnesses cannot silently refer to different
copies of the same ticket. Recover their unique original attempt positions. -/
namespace Q1.Progress.Native.Joint
open N9.ForwarderBatch (Inputs State Step Event Batch)
open ForwardCredit (View view Change)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {i j k q p l z b e : Nat}

inductive Stage where
  | inspect
  | copy
  | close

def Stage.count : Stage → View → Nat
  | .inspect => View.inspected
  | .copy => View.copied
  | .close => View.safe

inductive Happens (s : S) (q : Nat) : Stage → Event → Prop where
  | inspect (slot mask) : Happens s q .inspect (.inspect s q slot mask)
  | copy (slot) : Happens s q .copy (.copyToNvl s q slot)
  | wait : Happens s q .close (.fullWait s q)
  | skip : Happens s q .close (.skip s q)

def Occurrence (u : Run a) (d : D) (r : R) (s : S) (q : Nat) (stage : Stage) (i : Nat) :=
  ∃ ev, u.event d r i = some ev ∧ Happens s q stage ev

theorem grows {cfg : Inputs} {v w : View} {ev : Event} (stage : Stage)
    (step : Change cfg s v ev w) : stage.count v ≤ stage.count w := by
  cases step <;> cases stage <;>
    simp_all [Stage.count,View.copied,View.inspected]

theorem nondecreasing (u : Run a) (d r s) (stage : Stage) (i j) (le : i ≤ j) :
    stage.count (point u d r s i) ≤ stage.count (point u d r s j) := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    refine Nat.le_trans ih ?_
    rcases CreditBridge.change u d s r j with eq | ⟨ev,_,change⟩
    · exact Nat.le_of_eq (congrArg stage.count eq)
    · exact grows stage change

theorem ordinal {cfg : Inputs} {x y : State} {ev : Event} {stage : Stage}
    (step : Step cfg x ev y) (event : Happens s q stage ev) :
    stage.count (view s x) = q ∧ stage.count (view s y) = q+1 := by
  cases event <;> cases step <;>
    simp_all [Stage.count,View.copied,View.inspected,view,State.inspected,State.selected,
      Batch.select,Batch.next]

variable {stage : Stage}
theorem Occurrence.cross (hit : Occurrence u d r s q stage i) :
    Extra.Fifo.Cross (fun n => stage.count (point u d r s n)) i q := by
  obtain ⟨_,event,tag⟩ := hit
  obtain ⟨before,after⟩ := ordinal (u.emitted event) tag
  exact ⟨Nat.le_of_eq before,Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) after.symm⟩

theorem Occurrence.unique (left : Occurrence u d r s q stage i)
    (right : Occurrence u d r s q stage j) : i = j :=
  Extra.Fifo.once (nondecreasing u d r s stage) left.cross right.cross

theorem atInspect (hit : Inspects u d r s i q) : Occurrence u d r s q .inspect i :=
  ⟨_,hit.2.2,.inspect _ _⟩

theorem atCopy (hit : Copies u d r s i q) : Occurrence u d r s q .copy i := by
  obtain ⟨slot,event⟩ := hit.2.2
  exact ⟨_,event,.copy slot⟩

theorem atClose (hit : Route u d r s i k q) : Occurrence u d r s q .close k := by
  rcases hit with ⟨_,_,miss⟩|⟨_,_,_,_,_,wait⟩
  · exact ⟨_,miss.2.2,.skip⟩
  · exact ⟨_,wait.2.2,.wait⟩

/-- The submit, publish, inspect, skip/wait and report indices in two
sequences coincide, even if the later covering issues are different. -/
theorem uniqueSequence (x : Sequence u d s r q j p l b e z)
    {j' p' l' b' e' z' : Nat} (y : Sequence u d s r q j' p' l' b' e' z') :
    p = p' ∧ l = l' ∧ b = b' ∧ e = e' ∧ z = z' := by
  have posted := y.uniquePost l x.covers
  subst l'
  exact ⟨y.uniqueSubmit _ x.endpoint,rfl,(atInspect x.inspect).unique (atInspect y.inspect),
    (atClose x.route).unique (atClose y.route),y.uniqueStore _ x.done⟩

#assert_proof_axioms grows
#assert_proof_axioms nondecreasing
#assert_proof_axioms ordinal
#assert_proof_axioms Occurrence.cross
#assert_proof_axioms Occurrence.unique
#assert_proof_axioms atInspect
#assert_proof_axioms atCopy
#assert_proof_axioms atClose
#assert_proof_axioms uniqueSequence
end Q1.Progress.Native.Joint
