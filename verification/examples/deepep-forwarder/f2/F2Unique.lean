import F2Approval
import F2Control

/-! Relate the raw action stream to the frontier proof in both
directions. In particular a second use cannot hide outside the chosen
prefix, even if an extension contains arbitrary later polls. -/
namespace ForwardCredit
open CommVerify CommVerify.Readers
open N9.ForwarderBatch (Inputs Source Event Batch)

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {q i : Nat} {w : Warp} {k : Use} {op : Action n}

def Named (g : Spec n) (r : Fin n) (q : Nat) (k : Use) (op : Action n) : Prop :=
  match k with
  | .metadata => ∃ slot mask, op = Action.reader r (.inspect g.key.source q slot mask)
  | .copy => ∃ slot, op = Action.reader r (.copyToNvl g.key.source q slot)
  | .wait => op = Action.reader r (.fullWait g.key.source q)

theorem Occurred.named {a : Frame n} (h : Occurred g r q k a) : Named g r q k a.action := by
  cases k with
  | metadata => exact ⟨_,_,h.2⟩
  | copy => exact h.2.2
  | wait => exact h.2.2

private theorem pending {cfg : Inputs} {u : N9.ForwarderBatch.State} (well : cfg.wellFormed)
    (run : N9.ForwarderBatch.Reached cfg u) (src : Source) (ready : (view src u).phase = .pending) :
    cfg.routed src (view src u).safe = true := by
  induction run with
  | initial => contradiction
  | @step a b prior edge ih =>
    obtain ⟨e,step⟩ := edge
    have proj := project well prior step src
    generalize view src a = l at *
    generalize view src b = m at *
    cases proj with
    | same | report | retire => exact ih ready
    | copy _ on => exact on
    | _ => contradiction

def frontier (g : Spec n) (r : Fin n) (k : Use) (s : State n) := (s.atRow g r).frontier k

theorem actionChange (valid : Valid g) (run : Reached g s) (step : Step g s op t)
    (tag : Named g r q k op) :
    Need g r q k ∧ frontier g r k s = q ∧ frontier g r k t = q + 1 := by
  have localRun := (invariant valid run).localRun r
  cases k with
  | metadata =>
    obtain ⟨slot,mask,rfl⟩ := tag
    cases step with
    | reader edge _ =>
      generalize link : Event.inspect _ _ _ _ = e at edge
      cases edge with
      | @inspect b ph _ =>
        obtain ⟨src,ord,_⟩ := Event.inspect.inj link
        simp [Need,frontier,State.atRow,State.forward,view,ph,src,ord,
          N9.ForwarderBatch.State.inspected,View.frontier,View.inspected]
      | _ => contradiction
  | copy =>
    obtain ⟨slot,rfl⟩ := tag
    cases step with
    | reader edge _ =>
      generalize link : Event.copyToNvl _ _ _ = e at edge
      cases edge with
      | @copy b ph on =>
        obtain ⟨src,ord,_⟩ := Event.copyToNvl.inj link
        simp [Need,frontier,State.atRow,State.forward,view,ph,src,ord,on,
          N9.ForwarderBatch.State.selected,Batch.select,View.frontier,View.copied]
      | _ => contradiction
  | wait =>
    change op = _ at tag
    subst op
    cases step with
    | reader edge _ =>
      generalize link : Event.fullWait _ _ = e at edge
      cases edge with
      | @waited b ph =>
        obtain ⟨src,ord⟩ := Event.fullWait.inj link
        have hit := pending (valid.well r) localRun b.source (by simp [view,ph])
        simp [view,ph] at hit
        simp [Need,frontier,State.atRow,State.forward,view,ph,src,ord,hit,Batch.next,View.frontier]
      | _ => contradiction

theorem exactUse (valid : Valid g) (run : Run g s fs) (j : Fin fs.length) :
    Named g r q k (fs.get j).action ↔ Occurred g r q k (fs.get j) := by
  refine ⟨?_,Occurred.named⟩
  intro tag
  have prior := (run.before_at j).reachable
  have next := run.edge_at j
  obtain ⟨req,lo,hi⟩ := actionChange valid prior next tag
  exact (binding valid).crossing prior next (reader:=r) (old:=q) (kind:=k) req
    (Nat.le_of_eq lo) (Nat.lt_of_succ_le (Nat.le_of_eq hi.symm))

theorem increasing (valid : Valid g) (r : Fin n) (k : Use) (run : Reached g s)
    (step : Step g s op t) : frontier g r k s ≤ frontier g r k t := by
  cases step with
  | @reader j e u step _ =>
    by_cases same : r = j
    · subst j
      have fact := project (valid.well r) ((invariant valid run).localRun r) step g.key.source
      simp only [frontier,State.atRow,State.forward,Completion.bind_same]
      generalize view g.key.source (s.lane r) = a at *
      generalize view g.key.source u = b at *
      cases fact with
      | inspect ph | skip ph | copy ph | wait ph =>
        cases k <;> simp [View.frontier,View.inspected,View.copied,ph]
      | _ => cases k <;> exact Nat.le_refl _
    simp [frontier,State.atRow,State.forward,same]
  | _ => exact Nat.le_refl _

/-- Values after any transition are lower bounds at later cuts. -/
theorem afterBound (run : Run g s fs) (f : State n → Nat)
    (mono : ∀ {a b : State n} {x}, Reached g a → Step g a x b → f a ≤ f b)
    (j : Fin fs.length) : f (fs.get j).after ≤ f s := by
  induction run with
  | initial => exact Fin.elim0 j
  | @append a b ys x prior edge ih =>
    by_cases lt : j.val < ys.length
    · have h := Nat.le_trans (ih ⟨j.val,lt⟩) (mono prior.reachable edge)
      simpa [List.get_eq_getElem,List.getElem_append_left lt] using h
    have top := j.isLt
    simp at top
    have eq : j.val = ys.length := by omega
    simp [List.get_eq_getElem,eq]

theorem between (run : Run g s fs) (f : State n → Nat)
    (mono : ∀ {a b : State n} {x}, Reached g a → Step g a x b → f a ≤ f b)
    {j l : Fin fs.length} (lt : j.val < l.val) :
    f (fs.get j).after ≤ f (fs.get l).before := by
  have inside : j.val < (fs.take l.val).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt l.isLt)]
    exact lt
  simpa [List.get_eq_getElem] using afterBound (run.before_at l) f mono ⟨j.val,inside⟩

theorem unique (valid : Valid g) (run : Run g s fs) {j l : Fin fs.length}
    (left : Named g r q k (fs.get j).action) (right : Named g r q k (fs.get l).action) :
    j = l := by
  have direct (a b : Fin fs.length) (x : Named g r q k (fs.get a).action)
      (y : Named g r q k (fs.get b).action) (lt : a.val < b.val) : False := by
    have lo := (actionChange valid (run.before_at a).reachable (run.edge_at a) x).2.2
    have hi := (actionChange valid (run.before_at b).reachable (run.edge_at b) y).2.1
    have h := between run _ (increasing valid r k) lt
    omega
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (direct _ _ right left))
    (Nat.le_of_not_gt (direct _ _ left right)))

theorem allBefore (valid : Valid g) (run : Run g s fs) {j l : Fin fs.length}
    (read : Named g r q k (fs.get j).action)
    (write : (fs.get l).action = .land w i) (old : q < i) (slot : q % g.cap = i % g.cap) :
    j.val < l.val ∧ Current g (fs.get j).before q := by
  have later := run.edge_at l
  rw [write] at later
  have earlier := (overwrite valid (run.before_at l) later old slot).2.1
  have needed := (actionChange valid (run.before_at j).reachable (run.edge_at j) read).1
  obtain ⟨a,h,_⟩ := earlier r k needed
  have lt : a.val < l.val := Nat.lt_of_lt_of_le a.isLt (by simp)
  let b : Fin fs.length := ⟨a.val,Nat.lt_trans lt l.isLt⟩
  have eq : (fs.take l.val).get a = fs.get b := by simp [b,List.get_eq_getElem]
  rw [eq] at h
  have same := unique valid run read h.named
  exact ⟨same.symm ▸ (show b.val < l.val from lt),present valid run j ((exactUse valid run j).mp read)⟩

#assert_proof_axioms exactUse
#assert_proof_axioms unique
#assert_proof_axioms allBefore
end ForwardCredit
