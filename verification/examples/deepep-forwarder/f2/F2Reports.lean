import F2Rows

namespace ForwardCredit
open CommVerify CommVerify.Readers
open N9.ForwarderBatch (Event Inputs Source)

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {k : Nat} {op : Action n}

private theorem ifStore {cfg : Inputs} {src : Source} {a b : View} {e : Event}
    (change : Change cfg src a e b) (step : delta a b = .store k) :
    e = .batchStore (cfg.owner.report src) k ∧ a.safe = k ∧ a.phase = .idle ∧
    a.reported < k ∧ b.reported = k := by
  cases change <;> simp [delta] at step
  case retire => split at step <;> contradiction
  rename_i ph act grows
  simp [grows] at step
  subst k
  exact ⟨rfl,rfl,ph,grows,rfl⟩

private theorem added (valid : Valid g) (run : Reached g s) (edge : Step g s op t)
    (fresh : k ∉ s.book.seen r) (mem : k ∈ t.book.seen r) :
    op = .reader r (.batchStore ((g.lane r).owner.report g.key.source) k) ∧
    (s.atRow g r).safe = k ∧ (s.atRow g r).phase = .idle ∧
    (s.atRow g r).reported < k ∧ (t.atRow g r).reported = k := by
  cases edge with
  | @reader j e u step _ =>
    simp only [State.forward] at mem
    cases d : delta (s.atRow g j) (view g.key.source u) <;> rw [d] at mem
    case store value =>
      by_cases eq : r = j
      · subst j
        simp only [update,Completion.bind_same,List.mem_cons] at mem
        obtain rfl|old := mem
        · have mapped := project (valid.well r) ((invariant valid run).localRun r) step g.key.source
          obtain ⟨ev,safe,idle,gt,next⟩ := ifStore mapped d
          exact ⟨congrArg (Action.reader r) ev,safe,idle,gt,by
            simpa [State.atRow,State.forward] using next⟩
        · contradiction
      exact False.elim (fresh (by simpa [update,eq] using mem))
    all_goals exact False.elim (fresh mem)
  | @coord p h scan =>
    cases p <;> simp only [Scan,Poll.action,History.tick] at scan
    all_goals
      split at scan
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp scan
        exact False.elim (fresh mem)
      · contradiction
  | _ => exact False.elim (fresh mem)

/-- The sampled report is an actual store, possibly stale. Every
required access for this row is present strictly before that store.
No other source's report can substitute for it. -/
def Cut (g : Spec n) (fs : List (Frame n)) (r : Fin n) (k : Nat) (j : Fin fs.length) :=
  (fs.get j).action = .reader r (.batchStore ((g.lane r).owner.report g.key.source) k) ∧
  ((fs.get j).before.atRow g r).safe = k ∧ ((fs.get j).before.atRow g r).phase = .idle ∧
  ((fs.get j).before.atRow g r).reported < k ∧ ((fs.get j).after.atRow g r).reported = k ∧
  ∀ q, q < k → ∀ use, Need g r q use → ∃ a : Fin fs.length, a.val < j.val ∧
    Occurred g r q use (fs.get a) ∧ Current g (fs.get a).before q

theorem cutAt (valid : Valid g) (run : Run g s fs) (positive : 0 < k)
    (reported : k ∈ s.book.seen r) : ∃ j, Cut g fs r k j := by
  obtain ⟨j,no,yes⟩ := firstCross run (fun u => k ∈ u.book.seen r)
    (by simp [initial,Nat.ne_of_gt positive]) reported
  obtain ⟨ev,safe,idle,gt,next⟩ := added valid (run.before_at j).reachable (run.edge_at j) no yes
  refine ⟨j,ev,safe,idle,gt,next,?_⟩
  intro q lt use need
  obtain ⟨a,found⟩ := rowBefore valid (run.before_at j) (Nat.lt_of_lt_of_eq lt safe.symm) use need
  have before : a.val < j.val := Nat.lt_of_lt_of_le a.isLt (by simp)
  exact ⟨⟨a.val,Nat.lt_trans before j.isLt⟩,before,by simpa [List.get_eq_getElem] using found⟩

theorem sampled (valid : Valid g) (run : Run g s fs)
    (step : Step g s (.coord (.head r k)) t) : k = 0 ∨ ∃ j, Cut g fs r k j := by
  cases step with
  | coord edge =>
    simp only [Scan,Poll.action,History.tick] at edge
    split at edge
    · rename_i h
      rcases Nat.eq_zero_or_pos k with z|pos
      · exact .inl z
      exact .inr (cutAt valid run pos h.2)
    · contradiction

theorem latest (valid : Valid g) (run : Run g s fs) (r : Fin n) :
    s.book.cell.reported r ∈ s.book.seen r := by
  induction run with
  | initial => simp [initial]
  | append prior edge ih =>
    cases edge with
    | @reader i _ u _ _ =>
      simp only [State.forward]
      cases delta _ _ <;> by_cases eq : r = i <;> simp [update,eq,ih] <;> subst i <;> exact ih
    | @coord p h scan =>
      have kept := (scan_update valid scan (invariant valid prior.reachable).sound).2.2.1
      simp only [kept]
      cases p <;> simp only [Scan,Poll.action,History.tick] at scan
      all_goals
        split at scan
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp scan
          exact ih
        · contradiction
    | _ => exact ih

theorem trueFlag (valid : Valid g) (run : Run g s fs)
    (step : Step g s (.coord (.flag r true)) t) :
    s.book.cell.retired r = true ∧ (s.atRow g r).reported = g.count ∧
    (s.atRow g r).safe = g.count ∧
    (g.count = 0 ∨ ∃ j, Cut g fs r g.count j) := by
  have bit : s.book.cell.retired r = true := by
    cases step with
    | coord edge =>
      simp only [Scan,Poll.action,History.tick] at edge
      split at edge
      · rename_i cursor
        obtain ⟨c,h,_⟩ := Option.map_eq_some_iff.mp edge
        simp only [Credit.coordinate,↓reduceIte] at h
        repeat first | split at h | contradiction
        all_goals try contradiction
        rename_i _ val _ yes
        have eq : (⟨s.book.cell.cursor,val⟩ : Fin n) = r := Fin.ext cursor.symm
        rwa [eq] at yes
      · contradiction
  have inv := invariant valid run.reachable
  have reported := (inv.aligned r).report.symm.trans (inv.sound.retiredAtEnd r bit)
  obtain ⟨_,_,lo,mid,hi,pub,tot,_⟩ := inv.bounds r
  refine ⟨bit,reported,by omega,?_⟩
  rcases Nat.eq_zero_or_pos g.count with z|pos
  · exact .inl z
  right
  apply cutAt valid run pos
  have current : s.book.cell.reported r = g.count := (inv.aligned r).report.trans reported
  rw [←current]
  exact latest valid run r

#assert_proof_axioms cutAt
#assert_proof_axioms sampled
#assert_proof_axioms trueFlag
end ForwardCredit
