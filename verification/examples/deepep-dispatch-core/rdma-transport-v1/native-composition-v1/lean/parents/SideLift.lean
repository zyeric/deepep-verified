import NewGrant
import F2PipelineCredit

/-! Carry a column-local response into the original two-source
machine with all peer rings attached. No empty-column premise. -/
namespace InFlight.Product
open CommVerify CommVerify.Readers ForwardCredit ForwardCredit.Pipeline
open N9.ForwarderBatch (Source)
variable {n : Nat} {d : Joint.Link n} {p : Policies n} {s t : Model n}
    {xs : List (Record n)} {src : Source} {a : Op n}
    {v u : State n} {op : Action n} {ys : List (Frame n)}

def projectOne (src : Source) (f : Record n) := Joint.takeColumn src (toJoint f)
def column (src : Source) (xs : List (Record n)) := xs.map (projectOne src)

def LocalOp (op : Action n) := ∀ r e, op ≠ .reader r e

def Private (src : Source) (f : Record n) :=
  LocalOp (joint f.action src) ∧ f.after.output = f.before.output ∧
  ∀ y, y ≠ src → joint f.action y = .idle ∧
    f.after.input y = {(f.before.input y) with now := (f.before.input y).now + 1}

theorem side (atCol : s.input src = v) (edge : Step (d.column src) v op u) (off : LocalOp op) :
    ∃ a t, Act d p s a t ∧ joint a src = op ∧ t.input src = u ∧ Private src ⟨s,a,t⟩ := by
  subst v
  let lab : Joint.Label n := fun y => if y = src then op else .idle
  let next : Joint.System n := fun y => if y = src then u else {(s.input y) with now := (s.input y).now + 1}
  have pair : Joint.Act d s.input lab next := .side edge off
  have clear : LocalOp (lab 0) := by
    unfold lab
    split
    · exact off
    intro _ _ h; cases h
  have ack (r : Fin n) : Peer.Supply r (s.output r) (lab 0) := by
    generalize lab 0 = act at *
    cases act with
    | reader => exact False.elim (clear _ _ rfl)
    | _ => trivial
  refine ⟨_,_,.senders pair ack,by simp [joint,lab],by simp [next],?_,?_,?_⟩
  · simpa [joint,lab] using off
  · funext r
    change Peer.Announce r (p r) (s.output r) (lab 0) = s.output r
    generalize lab 0 = act at *
    cases act with
    | reader => exact False.elim (clear _ _ rfl)
    | _ => rfl
  intro y diff
  simp [joint,lab,next,diff]

theorem liftSegment (path : Segment (d.column src) v u ys)
    (only : ∀ f ∈ ys, LocalOp f.action) (atCol : s.input src = v) :
    ∃ t xs, Reuse.Trace (Act d p) s t xs ∧ column src xs = ys ∧ t.input src = u ∧
      t.output = s.output ∧ ∀ f ∈ xs, Private src f := by
  induction path with
  | initial => exact ⟨s,[],.initial,rfl,atCol,rfl,by simp⟩
  | @append a b trail op path edge ih =>
    obtain ⟨m,left,steps,pro,now,same,priv⟩ :=
      ih (fun f h => only f (by simp [h]))
    have localStep := only ⟨a,op,b⟩ (by simp)
    obtain ⟨z,r,one,act,out,last⟩ := side (p:=p) now edge localStep
    refine ⟨_,_,steps.append one,?_,out,last.2.1.trans same,?_⟩
    · rw [column,List.map_append,←show column src left = left.map (projectOne src) from rfl,pro]
      simp [projectOne,Joint.takeColumn,toJoint,now,out,act]
    intro f mem
    rcases List.mem_append.mp mem with front|final
    · exact priv _ front
    obtain rfl := List.mem_singleton.mp final
    exact last

theorem project (run : Prefix d p s xs) (src : Source) :
    Joint.Synced s.input ∧ Run (d.column src) (s.input src) (column src xs) := by
  obtain ⟨synced,cols⟩ := Joint.project (Pipeline.project run).1
  exact ⟨synced,by have h := cols src; rw [List.map_map] at h; exact h⟩

theorem split (same : Joint.Synced s.input) (path : Reuse.Trace (Act d p) s t xs) (src : Source) :
    Joint.Synced t.input ∧ Segment (d.column src) (s.input src) (t.input src) (column src xs) := by
  induction path with
  | initial => exact ⟨same,.initial⟩
  | append _ edge ih =>
    obtain ⟨next,each⟩ := Joint.split ih.1 (forward edge)
    refine ⟨next,?_⟩
    rw [column,List.map_append]
    exact ih.2.append (each src)

#assert_proof_axioms liftSegment
#assert_proof_axioms split
end InFlight.Product
