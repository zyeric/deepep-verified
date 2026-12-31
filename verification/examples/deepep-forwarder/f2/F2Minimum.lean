import F2Signals

/-! An advancing close returns exactly the minimum of the active head
loads since the previous close. No value is attributed to a retired
row whose flag suppressed the load. -/
namespace ForwardCredit
open CommVerify CommVerify.Readers
variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {m : Option Nat} {k : Nat} {op : Action n}

private inductive Update : Action n → Option Nat → Option Nat → Prop where
  | retain {m : Option Nat} {op : Action n} (pass : op ≠ .coord .close)
      (quiet : ∀ r k, op ≠ .coord (.head r k)) : Update op m m
  | load {m : Option Nat} (r : Fin n) (k : Nat) :
      Update (.coord (.head r k)) m (some (Credit.merge .minimum m k))
  | clear {m : Option Nat} : Update (.coord .close : Action n) m none

private theorem sampleStep (edge : Step g s op t) :
    Update op s.book.cell.sample t.book.cell.sample := by
  cases edge with
  | @reader r _ u _ _ =>
    simp only [State.forward]
    cases delta _ _ <;> exact .retain (by simp) (by simp)
  | @coord p h scan =>
    cases p <;> simp only [Scan,Poll.action,History.tick] at scan
    all_goals
      split at scan
      · obtain ⟨c,e,rfl⟩ := Option.map_eq_some_iff.mp scan
        simp only [Credit.coordinate] at e
        repeat first | split at e | contradiction
        all_goals try contradiction
        all_goals cases e
        all_goals first
        | exact .load _ _
        | exact .clear
        | change Update _ s.book.cell.sample s.book.cell.sample
          rw [show s.book.cell.sample = none by assumption]
          exact .clear
        | exact .retain (by simp) (by simp)
      · contradiction
  | _ => exact .retain (by simp) (by simp)

def ActiveRead (fs : List (Frame n)) (k : Nat) :=
  ∃ a ∈ fs, LastScan fs a ∧ ∃ r, a.action = .coord (.head r k)

private theorem add {ys : List (Frame n)} {a : Frame n} (run : Run g a.before ys)
    (more : a.action ≠ .coord .close) :
    ActiveRead (ys ++ [a]) k ↔ ActiveRead ys k ∨ ∃ r, a.action = .coord (.head r k) := by
  constructor
  · rintro ⟨b,mem,scan,tag⟩
    rcases List.mem_append.mp mem with seen|last
    · exact .inl ⟨b,seen,fun z ok => scan z (List.mem_append_left _ ok),tag⟩
    obtain rfl := List.mem_singleton.mp last
    exact .inr tag
  rintro (⟨b,mem,scan,tag⟩|tag)
  · refine ⟨b,List.mem_append_left _ mem,?_,tag⟩
    intro c inside lt
    rcases List.mem_append.mp inside with old|last
    · exact scan c old lt
    obtain rfl := List.mem_singleton.mp last
    exact more
  · refine ⟨a,by simp,?_,tag⟩
    intro b mem lt
    rcases List.mem_append.mp mem with prior|last
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp prior
      rw [length run,timeAt run j] at lt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt j.isLt) lt)
    obtain rfl := List.mem_singleton.mp last
    exact more

def Minimum (fs : List (Frame n)) (m : Option Nat) :=
  (∀ h, ActiveRead fs h → ∃ k, m = some k ∧ k ≤ h) ∧
  ∀ k, m = some k → ActiveRead fs k

private theorem close {a : Frame n} (run : Run g a.before fs) (done : a.action = .coord .close) :
    Minimum (fs ++ [a]) none := by
  refine ⟨?_,by simp⟩
  rintro h ⟨z,mem,last,r,head⟩
  rcases List.mem_append.mp mem with old|eq
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp old
    have bad := last a (by simp) (by rw [length run,timeAt run j]; exact j.isLt)
    contradiction
  obtain rfl := List.mem_singleton.mp eq
  simp [done] at head

private theorem updateMin {a : Frame n} {v : Option Nat} (run : Run g a.before fs)
    (step : Update a.action m v) (prior : Minimum fs m) : Minimum (fs ++ [a]) v := by
  generalize site : a.action = op at step
  cases step with
  | retain pass quiet =>
    refine ⟨?_,fun k h => (add run (by rw [site]; exact pass)).mpr (.inl (prior.2 k h))⟩
    intro h mem
    rcases (add run (by rw [site]; exact pass)).mp mem with old|⟨r,eq⟩
    · exact prior.1 h old
    exact False.elim (quiet r h (site.symm.trans eq))
  | clear => exact close run site
  | @load m r h =>
    have pass : a.action ≠ .coord .close := by rw [site]; simp
    have merged : Credit.merge .minimum m h ≤ h ∧
        (∀ x, m = some x → Credit.merge .minimum m h ≤ x) ∧
        (m = some (Credit.merge .minimum m h) ∨ Credit.merge .minimum m h = h) := by
      cases m <;> simp [Credit.merge] <;> omega
    constructor
    · intro p mem
      refine ⟨_,rfl,?_⟩
      rcases (add run pass).mp mem with old|⟨u,eq⟩
      · obtain ⟨x,same,low⟩ := prior.1 p old
        exact Nat.le_trans (merged.2.1 x same) low
      have eq' := site.symm.trans eq
      simp at eq'
      exact eq'.2 ▸ merged.1
    · intro k same
      obtain rfl := Option.some.inj same
      apply (add run pass).mpr
      rcases merged.2.2 with old|now
      · exact .inl (prior.2 _ old)
      exact .inr ⟨r,by rwa [now]⟩

theorem minimum (run : Run g s fs) : Minimum fs s.book.cell.sample := by
  induction run with
  | initial => simp [Minimum,ActiveRead,initial]
  | append prior edge ih => exact updateMin prior (sampleStep edge) ih

theorem paidMinimum (valid : Valid g) (run : Run g s fs)
    (step : Step g s (.coord .close) t) (advance : s.issued < t.issued) :
    ActiveRead fs t.issued ∧ (∀ k, ActiveRead fs k → t.issued ≤ k) ∧
    ∃ (r : Fin n) (j : Fin fs.length), Vote g fs r t.issued t.issued j ∧
      (fs.get j).action = .coord (.head r t.issued) := by
  have eq := (advanced valid step advance).1
  have winner := (minimum run).2 _ eq
  refine ⟨winner,?_,?_⟩
  · intro k a
    obtain ⟨v,h,le⟩ := (minimum run).1 k a
    rwa [Option.some.inj (h.symm.trans eq)] at le
  obtain ⟨a,mem,last,r,tag⟩ := winner
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have sample := run.edge_at j
  rw [tag] at sample
  exact ⟨r,j,⟨last,.inl tag,Nat.le_refl _,
    (sampled valid (run.before_at j) sample).resolve_left (by omega)⟩,tag⟩

#assert_proof_axioms minimum
#assert_proof_axioms paidMinimum
end ForwardCredit
