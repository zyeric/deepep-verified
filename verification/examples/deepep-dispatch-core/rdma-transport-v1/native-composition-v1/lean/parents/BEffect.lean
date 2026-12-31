import BClock

/-! Explain a strict B cut edge. Some fields are deliberately absent from
a ForwardCredit port. They must not be silently counted as F2 steps. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
variable {i n : Nat} {B : Launch} {v : Pair.Trace B} {c : D}

/-- The common observable fields. The projection excludes the intermediate
safe cursor. It can advance before a corresponding B report. -/
structure Shared where
  wire : Link
  report : R → Nat
  retired : R → Bool
  exited : Bool

def common (p : ForwardCredit.Port 8) : Shared :=
  ⟨⟨p.ready,p.sent,p.published,p.issued,p.applied⟩,p.report,p.retired,p.exited⟩

def observable (x : Cut) (d : D) (s : S) : Shared :=
  ⟨x.link d s,fun r => (x.port d r).report s,fun r => (x.port d r).retired,x.exited d⟩

theorem observed (a : Input) (x : World) (c d : D) (s : S) :
    common (CreditBridge.column a x c d s) = observable (x.cut a) d s := rfl

def Internal (x y : Cut) : Prop :=
  (∃ s, x.joined s = false ∧ y.joined s = true) ∨
  ∃ d r, (x.port d r).postedInputs < (y.port d r).postedInputs ∨
    (x.port d r).tail < (y.port d r).tail ∨
    (x.port d r).done < (y.port d r).done ∨ (x.port d r).head < (y.port d r).head

theorem totalFields {x y : Cut} (step : Grows x y) (fixed : ∀ d s, observable x d s = observable y d s)
    (quiet : ¬ Internal x y) : x = y := by
  have joined : x.joined = y.joined := by
    funext src
    cases h : x.joined src with
    | true => exact (step.joined src h).symm
    | false =>
      cases k : y.joined src with
      | true => exact (quiet (.inl ⟨src,h,k⟩)).elim
      | false => rfl
  have wires : x.link = y.link := funext fun d => funext fun s =>
    congrArg Shared.wire (fixed d s)
  have exited : x.exited = y.exited := funext fun d => congrArg Shared.exited (fixed d 0)
  have rows : x.port = y.port := by
    funext d r
    have same := step.port d r
    have report : (x.port d r).report = (y.port d r).report :=
      funext fun s => congrFun (congrArg Shared.report (fixed d s)) r
    have retired : (x.port d r).retired = (y.port d r).retired :=
      congrFun (congrArg Shared.retired (fixed d 0)) r
    have eq : (x.port d r).postedInputs = (y.port d r).postedInputs :=
      Nat.le_antisymm same.posted (Nat.le_of_not_gt (fun h => quiet (.inr ⟨d,r,.inl h⟩)))
    have tail : (x.port d r).tail = (y.port d r).tail :=
      Nat.le_antisymm same.tail (Nat.le_of_not_gt (fun h => quiet (.inr ⟨d,r,.inr (.inl h)⟩)))
    have done : (x.port d r).done = (y.port d r).done :=
      Nat.le_antisymm same.done (Nat.le_of_not_gt (fun h => quiet (.inr ⟨d,r,.inr (.inr (.inl h))⟩)))
    have head : (x.port d r).head = (y.port d r).head :=
      Nat.le_antisymm same.head (Nat.le_of_not_gt (fun h => quiet (.inr ⟨d,r,.inr (.inr (.inr h))⟩)))
    generalize x.port d r = left, y.port d r = right at *
    cases left; cases right
    simp only [Port.mk.injEq]
    exact ⟨report,eq,retired,tail,done,head⟩
  cases x; cases y
  simp only [Cut.mk.injEq]
  exact ⟨joined,wires,rows,exited⟩

theorem classifyEffect (step : Effective v c i) :
    (∃ d s, common (CreditBridge.column (B.slice c) (v.state i c) c d s) ≠
      common (CreditBridge.column (B.slice c) (v.state (i+1) c) c d s)) ∨
    ((∀ d s, observable ((v.channel c).cut i) d s = observable ((v.channel c).cut (i+1)) d s) ∧
      Internal ((v.channel c).cut i) ((v.channel c).cut (i+1))) := by
  by_cases h : ∀ d s, observable ((v.channel c).cut i) d s = observable ((v.channel c).cut (i+1)) d s
  · exact .inr ⟨h,Classical.byContradiction fun quiet => step.strict (totalFields step.grows h quiet).symm⟩
  · left
    apply Classical.byContradiction
    intro no
    exact h fun d s => Classical.byContradiction fun ne => no ⟨d,s,ne⟩

theorem engaged (step : Effective v c i) : Chosen v c i := by
  let w := v.channel c
  refine chosen (op := w.site i) rfl ?_
  intro idle
  have same : w.state (i+1) = w.state i := by
    rw [w.next,idle]
    simp [World.advance,Site.tx,Site.port,Site.wire,Tx.attempt,Endpoint.tick,Wire.attempt,Wire.credit]
  exact step.strict (congrArg (fun x : World => x.cut (B.slice c)) same)

#assert_proof_axioms observed
#assert_proof_axioms totalFields
#assert_proof_axioms classifyEffect
#assert_proof_axioms engaged
end Q1.Progress.Native.Joint
