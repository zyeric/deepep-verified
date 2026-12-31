import BMatchedCopy

/-! A measured journal identifies its own cut. Opposite suffixes can
preserve every boundary of all four F2 histories through that cut.
Neither side needs to choose a different reader route or a new bill. -/
namespace Q1.Progress.Native.Joint.Mapping.Archive
open Routed (recorded)
open Observe (Journal Journey Positions line whole Witnesses)
open CreditBridge
variable {c e : D} {log : Journal} {x y : Stamp} {clock : Positions}
  {w : Pair.Trace recorded} {fuel : Nat}

def AtLog (log : Journal) (v : Pair.Trace recorded) (l : Lines v) (c : D)
    (x : Stamp) (clock : Positions) :=
  Matched log v c x clock ((l.line c 0).point log.cut).frames

structure Opposite (log : Journal) (w : Pair.Trace recorded) (c e : D)
    (x y : Stamp) (clock : Positions) : Prop where
  branch : ArchivedFork (tape whole.offer log.cut) (whole.state log.cut) c e whole w x y
  determined : Witnesses c log x clock
  allPast : ∀ u : Pair.Trace recorded, Realizes u (tape whole.offer log.cut) →
    ∀ t f, Lift.Coupled (u.channel c) c 0 log.cut t f → Matched log u c x clock f
  exact : Admissible w
  every : ∀ i, CanFinish recorded (tape w.offer i) (w.state i)
  stalled : ∀ l : Lines w, ∀ i, ¬ Settled w l i
  branches : ∀ u : Pair.Trace recorded, Realizes u (tape whole.offer log.cut) →
    ∀ g : Window u log.cut, ∃ a : Lines whole, ∃ b : Lines w,
      Unchanged g a ∧ Unchanged g b ∧ AtLog log whole a c x clock ∧
      AtLog log w b c x clock ∧ Eventually (Settled whole a)

theorem opposite (branch : ArchivedFork (tape whole.offer log.cut) (whole.state log.cut)
    c e whole w x y) (identified : Witnesses c log x clock) :
    Opposite log w c e x y clock := by
  have clear := cleanFork branch.paths (normal _)
  have cold := branch.paths.other.cold
  have clean := clear.full cold
  obtain ⟨v0,w0⟩ := branch.paths.tape
  have any (u) (past : Realizes u (tape whole.offer log.cut)) :=
    (identified.every u past).2.1
  refine ⟨branch,identified,fun u past _ _ => matched (any u past),clean,clear.allCuts cold,
    fun _ i done => (branch.paths.never i).2 done.complete.1.toEnd,?_⟩
  intro u past g
  have held (v : Pair.Trace recorded) (real : Realizes v (tape whole.offer log.cut))
      (ok : Admissible v) : ∃ l : Lines v, Unchanged g l := by
    have h := joinAt past real ok
    rw [tape_length] at h
    exact h g
  obtain ⟨a,h⟩ := held whole v0 (execute _)
  obtain ⟨b,k⟩ := held w w0 clean
  exact ⟨a,b,h,k,matched (any whole v0) ((a.line c 0).point log.cut).paired,
    matched (any w w0) ((b.line c 0).point log.cut).paired,forever rfl _ (Execute.fair _)⟩

theorem measured (diff : c ≠ e) (ok : (Observe.measure c fuel).journal.reached = true) :
    let out := Observe.measure c fuel
    let j := out.journal
    out.oneShort = false ∧ out.sufficient = true ∧ 0 < j.cut ∧ j.cut ≤ fuel ∧
    Stream.Sorted j.reverseLog ∧ (j.reverseLog.map Prod.fst).Nodup ∧
    ∃ w x y times, Opposite j w c e x y times ∧
      AtLog j whole (currentLines recorded) c x times ∧
      (line (whole.channel c) x.read).requested = some (x.request,x.amount) := by
  obtain ⟨a,b,lo,hi,sorted,unique,w,x,y,t,branch,det,vt,_,actual⟩ := Observe.checked diff ok
  exact ⟨a,b,lo,hi,sorted,unique,w,x,y,t,opposite branch det,
    matched vt (((currentLines recorded).line c 0).point _).paired,actual⟩

#assert_proof_axioms opposite
#assert_proof_axioms measured
end Q1.Progress.Native.Joint.Mapping.Archive
