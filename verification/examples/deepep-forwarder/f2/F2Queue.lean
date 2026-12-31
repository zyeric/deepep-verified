import F2Minimum

/-! A nonempty in-flight interval always has a matching first delta.
This is an enabledness result at one cut. It makes no assertion that
the receiver or the scheduler will eventually take this step. -/
namespace ForwardCredit
open CommVerify CommVerify.Readers

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {p : Poll n} {h v : History.State n} {time : Nat} {op : Action n}

def Known (h : History.State n) (k : Nat) :=
  k = 0 ∨ ∃ x ∈ h.issues, x.post.head = k

def Chain (h : History.State n) :=
  ∀ k, Known h k → k < h.cell.head → ∃ x ∈ h.issues, x.pre.head = k

private theorem shape (scan : Scan g h time p v) (mono : h.cell.head ≤ v.cell.head) :
    (v.cell.head = h.cell.head ∧ v.issues = h.issues) ∨
    ∃ x, v.issues = x :: h.issues ∧ x.pre.head = h.cell.head ∧
      x.post.head = v.cell.head ∧ h.cell.head < v.cell.head := by
  cases p <;> simp only [Scan,Poll.action,History.tick] at scan
  all_goals
    split at scan
    · obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
      have grows : h.cell.head ≤ c.head := mono
      first
      | simp only
        split
        · rename_i yes
          exact .inr ⟨_,rfl,rfl,rfl,yes⟩
        exact .inl ⟨Nat.le_antisymm (Nat.le_of_not_gt (by assumption)) grows,rfl⟩
      | simp only [Credit.coordinate] at edge
        repeat first | split at edge | contradiction
        all_goals try contradiction
        all_goals cases edge <;> exact .inl ⟨rfl,rfl⟩
    · contradiction

theorem toTrace (reach : Reached g s) : ∃ fs, Run g s fs := by
  induction reach with
  | initial => exact ⟨[],.initial⟩
  | step _ edge ih =>
    obtain ⟨xs,run⟩ := ih
    obtain ⟨_,h⟩ := edge
    exact ⟨_,run.append h⟩

theorem queued (valid : Valid g) (run : Reached g s) :
    Known s.book s.applied ∧ Chain s.book := by
  induction run with
  | initial => exact ⟨.inl rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | @step a b prior act ih =>
    obtain ⟨x,edge⟩ := act
    cases edge with
    | @reader r e u _ _ =>
      simp only [State.forward]
      cases delta _ _ <;> exact ih
    | @coord p v step =>
      rcases shape step (scan_update valid step (invariant valid prior).sound).2.1 with ⟨eq,list⟩|⟨x,list,old,last,more⟩
      · change Known v a.applied ∧ Chain v
        simpa only [Known,Chain,list,eq] using ih
      have kept : ∀ k, Known a.book k → Known v k := by
        intro k kn
        rcases kn with z|⟨y,mem,id⟩
        · exact .inl z
        exact .inr ⟨y,by rw [list]; exact List.mem_cons_of_mem _ mem,id⟩
      refine ⟨kept _ ih.1,?_⟩
      change Chain v
      intro k kn lt
      have earlier : Known a.book k := by
        rcases kn with z|⟨y,mem,id⟩
        · exact .inl z
        rw [list] at mem
        rcases List.mem_cons.mp mem with rfl|tail
        · omega
        exact .inr ⟨y,tail,id⟩
      by_cases previous : k < a.book.cell.head
      · obtain ⟨y,mem,id⟩ := ih.2 k earlier previous
        exact ⟨y,by rw [list]; exact List.mem_cons_of_mem _ mem,id⟩
      have bound : k ≤ a.book.cell.head := by
        rcases earlier with z|⟨y,mem,id⟩
        · omega
        rw [←id]
        exact (invariant valid prior).saved _ mem
      exact ⟨x,by rw [list]; simp,by omega⟩
    | @applyCredit x mem fifo =>
      have inc : x.pre.head < x.post.head := by
        obtain ⟨xs,run⟩ := toTrace prior
        exact ((History.valid valid.positive (history valid run)).saved x mem).advances
      exact ⟨.inr ⟨x,mem,show x.post.head = a.applied + (x.post.head-x.pre.head) by omega⟩,ih.2⟩
    | _ => exact ih

theorem exactApply (valid : Valid g) (run : Reached g s) {x : History.Issue n}
    (edge : Step g s (.applyCredit x) t) :
    x.pre.head = s.applied ∧ x.post.head = t.applied ∧
    s.applied < t.applied ∧ t.applied ≤ s.issued := by
  cases edge with
  | applyCredit sent fifo =>
    obtain ⟨_,path⟩ := toTrace run
    have inc := ((History.valid valid.positive (history valid path)).saved x sent).advances
    have upper := (invariant valid run).saved x sent
    unfold State.arrive
    simp only
    omega

theorem canApply (valid : Valid g) (run : Reached g s) (pending : s.applied < s.issued) :
    ∃ x t, Step g s (.applyCredit x) t ∧ s.applied < t.applied ∧
      t.applied ≤ s.issued ∧ t.issued = s.issued := by
  obtain ⟨known,chain⟩ := queued valid run
  obtain ⟨x,mem,fifo⟩ := chain _ known pending
  have edge : Step g s (.applyCredit x) (s.arrive x) := .applyCredit mem fifo
  have result := exactApply valid run edge
  exact ⟨x,_,edge,result.2.2.1,result.2.2.2,rfl⟩

theorem noDuplicate (valid : Valid g) (run : Run g s fs) {x y : History.Issue n}
    {j l : Fin fs.length} (lt : j.val < l.val)
    (left : (fs.get j).action = .applyCredit x)
    (right : (fs.get l).action = .applyCredit y) :
    x.post.head ≤ y.pre.head ∧ x ≠ y := by
  have before := run.edge_at j
  have after := run.edge_at l
  rw [left] at before
  rw [right] at after
  obtain ⟨p,r,h,_⟩ := exactApply valid (run.before_at j).reachable before
  have q := (exactApply valid (run.before_at l).reachable after).1
  have bound := between run State.applied (fun a e => (monotoneControl valid a e).1) lt
  exact ⟨by omega,fun same => by subst y; omega⟩

#assert_proof_axioms exactApply
#assert_proof_axioms canApply
#assert_proof_axioms noDuplicate
end ForwardCredit
