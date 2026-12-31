import AHPrivate

/-! Lift independent work into the actual F2 product. Inactive columns
keep all data and only tick. In particular a ring completion, which
would be invisible to Joint alone, cannot hide in such a segment. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

abbrev Segment (a : Input) (c d : D) :=
  Reuse.Trace (Act (link a c d) (a.policy d))

theorem concat (l : Segment a c d v m xs) (r : Segment a c d m t ys) :
    Segment a c d v t (xs ++ ys) := by
  induction r with
  | initial => simpa using l
  | append _ edge ih => rw [←List.append_assoc]; exact ih.append edge

theorem frozen (e : Act (link a c d) (a.policy d) v o t) (same : t.output = v.output) (s : S) :
    tags s o = tag (joint o s) := by
  cases e with
  | senders => rfl
  | @receive r n pos _ =>
    have h := congrArg (fun f => (f r).done) same
    simp only [ForwardCredit.Pipeline.reply,CommVerify.Completion.bind_same,N9.Batching.pull] at h
    split at h <;> exact False.elim ((Nat.ne_of_lt pos) h.symm)

theorem sideStats (steps : Segment a c d v t xs) (privateCol : ∀ f ∈ xs, Private s f) :
    labels s xs = (InFlight.Product.column s xs).flatMap (fun f => tag f.action) ∧
    ∀ j, j ≠ s → labels j xs = [] ∧ ∃ k, t.input j = {(v.input j) with now := k} := by
  induction steps with
  | initial => exact ⟨rfl,fun j _ => ⟨rfl,_,rfl⟩⟩
  | @append p q old act _ e ih =>
    obtain ⟨pre,other⟩ := ih fun f h => privateCol f (by simp [h])
    have last := privateCol ⟨p,act,q⟩ (by simp)
    have eq := frozen e last.2.1
    constructor
    · simp only [labels,InFlight.Product.column,List.map_append,List.flatMap_append,
        List.map_singleton,List.flatMap_singleton,eq]
      exact congrArg (· ++ tag (joint act s)) pre
    intro j diff
    obtain ⟨none,k,time⟩ := other j diff
    obtain ⟨off,now⟩ := last.2.2 j diff
    change joint act j = .idle at off
    change q.input j = {(p.input j) with now := (p.input j).now+1} at now
    refine ⟨?_,(p.input j).now+1,now.trans ?_⟩
    · simp only [labels,List.flatMap_append,List.flatMap_singleton,eq,off,tag,List.append_nil]
      exact none
    rw [time]

theorem liftPrivate (part : Local (spec a c d s) (v.input s) z k) :
    ∃ t xs, Segment a c d v t xs ∧ labels s xs = k ∧ t.input s = z ∧ t.output = v.output ∧
      ∀ j, j ≠ s → labels j xs = [] ∧ ∃ n, t.input j = {(v.input j) with now := n} := by
  obtain ⟨trail,run,only,lab⟩ := part
  obtain ⟨q,steps,path,col,here,out,each⟩ :=
    InFlight.Product.liftSegment (p := a.policy d) (s := v) (src := s) run only rfl
  obtain ⟨eq,other⟩ := sideStats path each
  rw [col,lab] at eq
  exact ⟨q,steps,path,eq,here,out,other⟩

theorem keepSide (path : Prefix (link a c d) (a.policy d) v fs)
    (steps : Segment a c d v t xs) (s : S) : Preserves (v.input s) (t.input s) :=
  keepsMany (InFlight.Product.split (InFlight.Product.project path s).1 steps s).2

theorem privateBoth (init : u.state 0 = World.initial a) (ok : ReadAt u d i)
    (path : Prefix (link a c d) (a.policy d) v fs)
    (h : Snapshot d (u.state i) v) (past : ∀ s, Past u d s i (v.input s)) :
    ∃ t xs, Segment a c d v t xs ∧ Snapshot d (beforeOwners u i) t ∧
      ∀ s, labels s xs = controls u d s i := by
  obtain ⟨x,left,L⟩ := privateMove init ok (h.sources 0) (past 0)
    (InFlight.Product.project path 0).2.reachable
  obtain ⟨p,ps,le,labs,lx,lo,other⟩ := liftPrivate left
  obtain ⟨empty,n,now⟩ := other 1 (by decide)
  have h1 : Fields d 1 (u.state i) (p.input 1) := now.symm ▸ (h.sources 1).tick n
  have mid : Prefix (link a c d) (a.policy d) p (fs ++ ps) := concat path le
  obtain ⟨y,right,R⟩ := privateMove init ok h1 ((past 1).later (keepSide path le 1))
    (InFlight.Product.project mid 1).2.reachable
  obtain ⟨q,qs,re,rabs,ry,ro,another⟩ := liftPrivate right
  obtain ⟨silent,m,still⟩ := another 0 (by decide)
  refine ⟨q,ps ++ qs,concat le re,⟨?_,?_⟩,?_⟩
  · intro j
    rcases two j with rfl|rfl
    · rw [still,lx]; exact L.tick m
    rw [ry]; exact R
  · intro r
    rw [ro,lo]; exact h.outputs r
  intro j
  rw [labels,List.flatMap_append]
  change labels j ps ++ labels j qs = _
  rcases two j with rfl|rfl
  · rw [labs,silent,List.append_nil]
  rw [empty,rabs,List.nil_append]

#assert_proof_axioms privateBoth
end Q1.Progress.CreditBridge.Lift
