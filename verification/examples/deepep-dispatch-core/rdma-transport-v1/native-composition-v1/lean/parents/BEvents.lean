import BPrefix

/-! Actual events and frames for one original tick. A failed read can be
an enabled N9 event even when the endpoint has not changed. -/
namespace Q1.Progress.Native
open N9.ForwarderBatch (Event State Step Frame)
variable {a : Input} {x y : World} {o : Attempt} {d : D} {r : R} {s : S}

def emit (a : Input) (x : World) (o : Attempt) (d : D) (r : R) :=
  (x.endp d r).event a d r (x.tails d) (o.site.port (x.values a o) d r)

def logEntry (a : Input) (x : World) (o : Attempt) (y : World) (d : D) (r : R) : Option Frame :=
  (emit a x o d r).map fun e => ⟨(x.endp d r).owner,e,(y.endp d r).owner⟩

theorem event_eq (u : Run a) (d r i) :
    emit a (u.state i) (u.offer i) d r = u.event d r i := rfl

theorem entry_eq (u : Run a) (d r i) :
    logEntry a (u.state i) (u.offer i) (u.state (i+1)) d r = u.entry d r i := rfl

theorem journal_succ (u : Run a) (d r i) :
    u.journal d r (i+1) =
      u.journal d r i ++ (logEntry a (u.state i) (u.offer i) (u.state (i+1)) d r).toList := by
  rw [entry_eq,Run.journal,Run.journal,List.range_succ,List.filterMap_append]
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases u.entry d r i <;> rfl

theorem records (hx : World.Reach a x) (e : World.tick a o x = some y) (d r) :
    Records (a.cfg d r) (x.endp d r).owner (y.endp d r).owner (emit a x o d r) := by
  obtain rfl := Option.some.inj e
  exact ((World.valid hx).endp d r).records ((World.valid hx).tailBound d) _

theorem quiet (hx : World.Reach a x) (e : World.tick a o x = some y)
    (skip : emit a x o d r = none) : (y.endp d r).owner = (x.endp d r).owner := by
  have step := records hx e d r
  rw [skip] at step
  exact step

theorem step (hx : World.Reach a x) (e : World.tick a o x = some y)
    {ev : Event} (hit : emit a x o d r = some ev) :
    Step (a.cfg d r) (x.endp d r).owner ev (y.endp d r).owner ∧
    ev.nonRegressive (x.endp d r).owner := by
  have recd := records hx e d r
  rw [hit] at recd
  exact recd

theorem enabled (hx : World.Reach a x) (o : Attempt) (d r) :
    (emit a x o d r).isSome = true ↔
      o.site = ownerSite d r (x.endp d r).owner ∧ (x.endp d r).owner.retiredBit = false :=
  (driveRun hx (fun _ => o)).logged d r 0

theorem only (hx : World.Reach a x) {e f : Event} {d' : D} {r' : R}
    (left : emit a x o d r = some e) (right : emit a x o d' r' = some f) :
    d = d' ∧ r = r' ∧ e = f := by
  have he := ((enabled hx o d r).mp (by rw [left]; rfl)).1
  have hf := ((enabled hx o d' r').mp (by rw [right]; rfl)).1
  have eq := he.symm.trans hf
  have both : d = d' ∧ r = r' := by
    unfold ownerSite at eq
    split at eq <;> split at eq <;> first | exact Site.run.inj eq | exact Site.waitCopy.inj eq | contradiction
  obtain ⟨rfl,rfl⟩ := both
  exact ⟨rfl,rfl,Option.some.inj (left.symm.trans right)⟩

theorem sampled (cfg : N9.ForwarderBatch.Inputs) (z : State) (h : Nat) (t : S → Nat)
    {v : Nat} (read : Forward.action cfg z h t = .pollSource s (some v)) :
    v = t s := by
  unfold Forward.action Forward.poll at read
  split at read <;> (try split at read) <;> simp_all
  exact read.2.symm.trans (congrArg t read.1)

theorem supplied (hx : World.Reach a x) {v : Nat}
    (hit : emit a x o d r = some (.pollSource s (some v))) :
    (x.endp d r).owner.rdmaTail s ≤ v ∧ v ≤ x.tails d s := by
  have bound := ((World.valid hx).endp d r).within s
  have one (h : Nat) (t : S → Nat)
      (e : (x.endp d r).action a d r (x.tails d) h t = .pollSource s (some v)) :
      (x.endp d r).owner.rdmaTail s ≤ v ∧ v ≤ x.tails d s := by
    have got := sampled _ _ _ _ e
    rw [got]
    exact ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨bound,Nat.min_le_right _ _⟩⟩
  unfold emit at hit
  generalize o.site.port (x.values a o) d r = k at hit
  cases k <;> simp only [Endpoint.event] at hit
  all_goals (try split at hit) <;> first | contradiction | exact one _ _ (Option.some.inj hit)

theorem nvlSample {v : Nat}
    (hit : emit a x o d r = some (.readNvlHead v)) :
    v ≤ (x.endp d r).window.head := by
  have one (h : Nat) (t : S → Nat)
      (e : (x.endp d r).action a d r (x.tails d) h t = .readNvlHead v) :
      v ≤ (x.endp d r).window.head := by
    unfold Endpoint.action Forward.action at e
    split at e <;> (try split at e) <;> try contradiction
    rw [← Event.readNvlHead.inj e]
    exact Nat.min_le_right _ _
  unfold emit at hit
  generalize o.site.port (x.values a o) d r = k at hit
  cases k <;> simp only [Endpoint.event] at hit
  all_goals (try split at hit) <;> first | contradiction | exact one _ _ (Option.some.inj hit)

#assert_proof_axioms records
#assert_proof_axioms journal_succ
#assert_proof_axioms step
#assert_proof_axioms quiet
#assert_proof_axioms enabled
#assert_proof_axioms only
#assert_proof_axioms supplied
#assert_proof_axioms nvlSample
end Q1.Progress.Native
