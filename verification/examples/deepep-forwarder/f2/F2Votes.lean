import F2Reports

namespace ForwardCredit
open CommVerify CommVerify.Readers

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {k : Nat} {op : Action n}

def Supports (m : Option Nat) (r : Fin n) (op : Action n) : Prop :=
  op = .coord (.flag r true) ∨ ∃ v k, m = some v ∧ v ≤ k ∧ op = .coord (.head r k)

private theorem withLoad (r : Fin n) (op : Action n) (m : Option Nat) (k : Nat)
    (earlier : Supports m r op) : Supports (some (Credit.merge .minimum m k)) r op := by
  rcases earlier with flag|⟨v,a,rfl,lo,eq⟩
  · exact .inl flag
  exact .inr ⟨_,a,rfl,Nat.le_trans (Nat.min_le_left v k) lo,eq⟩

/-- A skeleton obtained by projecting History, with an explicit witness
for the row that moved the scan. -/
private inductive Part (a : Action n) (c d : Credit n) : Prop where
  | same (notClose : a ≠ .coord .close) (cursor : d.cursor = c.cursor)
      (sample : d.sample = c.sample) (live : d.stopped = c.stopped)
  | move (i : Fin n) (notClose : a ≠ .coord .close) (live : c.stopped = false)
      (before : i.val = c.cursor) (after : d.cursor = c.cursor+1)
      (new : Supports d.sample i a)
      (keep : ∀ (r : Fin n) x, Supports c.sample r x → Supports d.sample r x)
  | reset (zero : d.cursor = 0 ∨ d.stopped = true)

private theorem part (step : Step g s op t) : Part op s.book.cell t.book.cell := by
  cases step with
  | @reader i e u _ _ =>
    simp only [State.forward]
    cases delta _ _ <;> exact .same (by simp) rfl rfl rfl
  | @coord p h scan =>
    cases p with
    | flag i yes =>
      simp only [Scan,Poll.action,History.tick] at scan
      split at scan
      · rename_i cursor
        obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
        cases yes <;> simp only [Credit.coordinate,↓reduceIte,Bool.false_eq_true] at edge
        all_goals repeat first | split at edge | contradiction
        all_goals try contradiction
        · cases edge
          exact .same (by simp) rfl rfl rfl
        · cases edge
          exact .move i (by simp) (Bool.eq_false_iff.mpr (by assumption)) cursor rfl
            (.inl rfl) (fun _ _ h => h)
      · contradiction
    | head i value =>
      simp only [Scan,Poll.action,History.tick] at scan
      split at scan
      · rename_i enabled
        obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
        simp only [Credit.coordinate] at edge
        repeat first | split at edge | contradiction
        all_goals try contradiction
        cases edge
        refine .move i (by simp) (Bool.eq_false_iff.mpr (by assumption)) enabled.1 rfl
          (.inr ⟨_,value,rfl,?_,rfl⟩) (fun r x h => withLoad r x _ _ h)
        cases s.book.cell.sample <;> simp [Credit.merge,Nat.min_le_right]
      · contradiction
    | close =>
      simp only [Scan,Poll.action,History.tick] at scan
      split at scan
      · obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
        simp only [Credit.coordinate] at edge
        repeat first | split at edge | contradiction
        all_goals try contradiction
        all_goals cases edge <;> apply Part.reset <;> simp
      · contradiction
  | _ => exact .same (by simp) rfl rfl rfl

def LastScan (fs : List (Frame n)) (a : Frame n) :=
  ∀ b ∈ fs, a.before.now < b.before.now → b.action ≠ .coord .close

def Votes (fs : List (Frame n)) (c : Credit n) :=
  c.stopped = false → ∀ r : Fin n, r.val < c.cursor →
    ∃ a ∈ fs, Supports c.sample r a.action ∧ LastScan fs a

private theorem extend {a z : Frame n} (prior : LastScan fs a)
    (step : z.action ≠ .coord .close) : LastScan (fs ++ [z]) a := by
  intro b member lt
  rcases List.mem_append.mp member with mem|last
  · exact prior b mem lt
  rcases List.mem_singleton.mp last with rfl
  exact step

theorem votes (run : Run g s fs) : Votes fs s.book.cell := by
  induction run with
  | initial => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | @append a b xs x prior step ih =>
    intro live j lt
    cases part step with
    | same openStep cursor amount stop =>
      rw [stop] at live
      rw [cursor] at lt
      obtain ⟨z,mem,paid,last⟩ := ih live j lt
      exact ⟨z,List.mem_append_left _ mem,amount ▸ paid,extend last openStep⟩
    | move i openStep active start finish new keep =>
      rw [finish] at lt
      by_cases eq : j = i
      · subst j
        refine ⟨⟨a,x,b⟩, by simp,new,?_⟩
        intro z member later
        rcases List.mem_append.mp member with mem|last
        · obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
          change a.now < _ at later
          rw [length prior,timeAt prior k] at later
          exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt k.isLt) later)
        · rcases List.mem_singleton.mp last with rfl
          exact openStep
      · have earlier : j.val < a.book.cell.cursor := by omega
        obtain ⟨z,mem,paid,last⟩ := ih active j earlier
        exact ⟨z,List.mem_append_left _ mem,keep j _ paid,extend last openStep⟩
    | reset zero =>
      rcases zero with h|h
      · omega
      · simp [h] at live

theorem advanced (valid : Valid g)
    (step : Step g s (.coord .close) t) (positive : s.issued < t.issued) :
    s.book.cell.sample = some t.issued ∧ s.book.cell.cursor = n ∧
      s.book.cell.stopped = false ∧ s.issued + g.chunk ≤ t.issued := by
  cases step with
  | coord scan =>
    simp only [Scan,Poll.action,History.tick] at scan
    split at scan
    · obtain ⟨c,edge,rfl⟩ := Option.map_eq_some_iff.mp scan
      simp only [Credit.coordinate] at edge
      repeat first | split at edge | contradiction
      all_goals try contradiction
      all_goals cases edge
      · exact False.elim (Nat.lt_irrefl s.issued positive)
      rename_i notStopped full _ v sample
      have pos := valid.positive
      simp only [State.issued,Credit.commitHead,Spec.config] at positive ⊢
      by_cases enough : g.chunk ≤ v - s.book.cell.head
      · simp only [enough,↓reduceIte] at positive ⊢
        exact ⟨sample,full.1,Bool.eq_false_iff.mpr notStopped,by omega⟩
      · simp [enough] at positive
    · contradiction

#assert_proof_axioms votes
#assert_proof_axioms advanced
end ForwardCredit
