import BNativePort

/-! Direct row premises indexed by the same input and both source domains.
No Step of the credit machine is assumed or manufactured here. -/
namespace Q1.Progress.Native
open N9.ForwarderBatch (Event Step)
open ForwardCredit (Key Supplied)
variable {a : Input} {x y : World} {o : Attempt}

def spec (a : Input) (k : Key) : ForwardCredit.Joint.Link 8 :=
  ⟨k,a.total k.domain,4,2,a.cfg k.domain⟩

theorem well (a : Input) (k : Key) : (spec a k).Valid := by
  intro s
  exact ⟨by decide,show 0 < 4 by decide,show 0 < 2 by decide,a.formed k.domain,fun r => a.size k.domain r s,fun _ => rfl⟩

theorem hits (cfg : N9.ForwarderBatch.Inputs) (s i) :
    ForwardCredit.Nvl.hits cfg s i = N9.CoordinatorWindow.hits cfg s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [N9.CoordinatorWindow.hits.eq_2,← ih]
    cases h : cfg.routed s i <;>
      simp [ForwardCredit.Nvl.hits,DeepEPTwoTarget.selectedInputs,List.range_succ,h]

theorem rows (a : Input) (d r) : ForwardCredit.Nvl.rows (a.cfg d r) = a.rows d r := by
  rw [ForwardCredit.Nvl.rows,a.size,a.size,hits,hits]
  rfl

theorem nvl (hx : World.Reach a x) (d r) :
    let p := x.endp d r
    p.owner.nvlHead ≤ p.window.head ∧ p.window.tail = p.owner.nvlPublished ∧
    p.owner.nvlHead ≤ p.owner.nvlPublished ∧ p.owner.nvlPublished ≤ p.owner.nvlTail ∧
    p.owner.nvlTail ≤ a.rows d r ∧
    p.owner.nvlTail = ForwardCredit.Nvl.count (a.cfg d r) 0 p.owner + ForwardCredit.Nvl.count (a.cfg d r) 1 p.owner := by
  have valid := (World.valid hx).endp d r
  obtain ⟨l,m,h⟩ := ForwardCredit.Nvl.published (a.formed d r) valid.reached
  rw [rows] at h
  exact ⟨valid.cached,valid.equal,l,m,h,ForwardCredit.Nvl.total (a.formed d r) valid.reached⟩

structure Row (a : Input) (x : World) (o : Attempt) (y : World) (d : D) (r : R) (e : Event) : Prop where
  logged : emit a x o d r = some e
  unique : ∀ d' r' e', emit a x o d' r' = some e' → d = d' ∧ r = r' ∧ e = e'
  actual : Step (a.cfg d r) (x.endp d r).owner e (y.endp d r).owner
  coherent : e.nonRegressive (x.endp d r).owner
  columns : ∀ s, Supplied s (x.tails d s) e
  others : ∀ d' r', (d',r') ≠ (d,r) → (y.endp d' r').owner = (x.endp d' r').owner

theorem row (hx : World.Reach a x) (edge : World.tick a o x = some y) {d r e}
    (hit : emit a x o d r = some e) : Row a x o y d r e := by
  refine ⟨hit,fun _ _ _ => only hx hit,(step hx edge hit).1,(step hx edge hit).2,supply hx hit,?_⟩
  intro u v ne
  apply quiet hx edge
  cases h : emit a x o u v with
  | none => rfl
  | some ev =>
    obtain ⟨rfl,rfl,_⟩ := only hx hit h
    contradiction

theorem classify (hx : World.Reach a x) (edge : World.tick a o x = some y) :
    (∀ d r, emit a x o d r = none ∧ (y.endp d r).owner = (x.endp d r).owner) ∨
      ∃ d r e, Row a x o y d r e := by
  by_cases any : ∃ d r e, emit a x o d r = some e
  · obtain ⟨d,r,e,h⟩ := any
    exact .inr ⟨d,r,e,row hx edge h⟩
  · left
    intro d r
    cases h : emit a x o d r with
    | none => exact ⟨rfl,quiet hx edge h⟩
    | some e => exact (any ⟨d,r,e,h⟩).elim

#assert_proof_axioms well
#assert_proof_axioms hits
#assert_proof_axioms rows
#assert_proof_axioms nvl
#assert_proof_axioms row
#assert_proof_axioms classify
end Q1.Progress.Native
