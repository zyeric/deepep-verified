import F2Reuse

namespace ForwardCredit
open CommVerify CommVerify.Readers
variable {n : Nat} {g : Spec n} {s t : State n} {op : Action n} {fs : List (Frame n)}

def event (g : Spec n) (a : Frame n) : Option (History.Action n) :=
  match a.action with
  | .reader r _ => (delta (a.before.atRow g r) (a.after.atRow g r)).action r
  | .coord p => some (p.action a.before.now)
  | _ => none

/-- Reconstruct the finish time from the first crossing. On unfinished
tickets this is the length, never used to justify an issue. -/
def finish (fs : List (Frame n)) (r : Fin n) (q : Nat) :=
  fs.findIdx (fun a => decide (q < a.after.book.done r))

theorem length (run : Run g s fs) : s.now = fs.length := by
  induction run with
  | initial => rfl
  | append _ edge ih =>
    have plus : ∀ {a b : State n} {x}, Step g a x b → b.now = a.now+1 := by
      intro a b x step
      cases step <;> rfl
    rw [plus edge,ih]
    simp

theorem reflect (valid : Valid g) (run : Reached g s) (edge : Step g s op t)
    (f : Fin n → Nat → Nat) (timed : Timed f s.now (event g ⟨s,op,t⟩)) :
    HStep g f s.book (event g ⟨s,op,t⟩) t.book := by
  cases edge with
  | @reader r e u localStep supply =>
    have eq : (s.forward g r u).atRow g r = view g.key.source u := by
      simp [State.atRow,State.forward]
    simp only [event,eq] at timed ⊢
    exact ((invariant valid run).row valid localStep supply).2.2 f timed
  | coord step => exact scan_step step _
  | _ => rfl

theorem monotone (valid : Valid g) (run : Reached g s) (edge : Step g s op t) (r : Fin n) :
    s.book.done r ≤ t.book.done r := by
  cases edge with
  | @reader j e u localStep supply =>
    obtain ⟨a,_,_⟩ := (invariant valid run).row valid localStep supply
    have old := ((invariant valid run).aligned j).done
    change s.book.done r ≤
      (update s.book j s.now (delta (s.atRow g j) (view g.key.source u))).done r
    by_cases same : r = j
    · subst r
      change s.book.done j ≤ (s.forward g j u).book.done j
      rw [a.done,old]
      have h : Change (g.lane j) g.key.source (s.atRow g j) e (view g.key.source u) :=
        project (valid.well j) ((invariant valid run).localRun j) localStep _
      generalize s.atRow g j = v at *
      generalize view g.key.source u = w at *
      cases h <;> simp
    · cases delta (s.atRow g j) (view g.key.source u) <;> simp [update,same]
  | coord step =>
    rw [show _ = s.book.done from (scan_update valid step (invariant valid run).sound).2.2.2.2.1]
    exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem past (valid : Valid g) (run : Run g s fs) (r : Fin n) :
    ∀ a ∈ fs, a.after.book.done r ≤ s.book.done r := by
  induction run with
  | initial => simp
  | append prior edge ih =>
    intro a mem
    rcases List.mem_append.mp mem with earlier|last
    · exact Nat.le_trans (ih a earlier) (monotone valid prior.reachable edge r)
    · rcases List.mem_singleton.mp last with rfl
      exact Nat.le_refl _

theorem timing (valid : Valid g) (run : Run g s fs) :
    ∀ a ∈ fs, Timed (finish fs) a.before.now (event g a) := by
  intro a mem
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have pre := run.before_at j
  have atEdge := run.edge_at j
  generalize encountered : event g (fs.get j) = e
  cases e with
  | none => trivial
  | some e =>
    cases e with
    | complete r q =>
      have sample := reflect valid pre.reachable atEdge (fun _ _ => (fs.get j).before.now)
        (by rw [show event g _ = _ from encountered]; rfl)
      rw [show event g _ = _ from encountered] at sample
      simp only [HStep,History.tick] at sample
      split at sample
      · rename_i enabled
        have value := congrArg (fun z : History.State n => z.done r) (Option.some.inj sample)
        simp only [Completion.bind_same] at value
        have index : (fs.get j).before.now = j.val := by
          rw [length pre,List.length_take,Nat.min_eq_left (Nat.le_of_lt j.isLt)]
        change finish fs r q = _
        rw [index]
        refine (List.findIdx_eq j.isLt).mpr ⟨decide_eq_true ?_,?_⟩
        · change q < (fs.get j).after.book.done r
          omega
        · intro k earlier
          have prior := past valid pre r (fs[k]'(Nat.lt_trans earlier j.isLt))
            (List.mem_take_iff_getElem.mpr ⟨k,by omega,rfl⟩)
          exact decide_eq_false (Nat.not_lt_of_ge (Nat.le_trans prior (Nat.le_of_eq enabled.1)))
      · contradiction
    | _ => trivial

private theorem snoc {α β : Type} {a : α} {xs : List α} {x y : β} {f : α → β → Option β}
    (played : replay f xs x = some y) : replay f (xs ++ [a]) x = f a y := by
  induction xs generalizing x with
  | nil => simp [replay] at played; simp [replay,played]
  | cons b xs ih =>
    cases h : f b x with
    | none => simp [replay,h] at played
    | some z => simpa [replay,h] using ih (x:=z) (by simpa [replay,h] using played)

theorem play (valid : Valid g) (run : Run g s fs) (f : Fin n → Nat → Nat)
    (times : ∀ a ∈ fs, Timed f a.before.now (event g a)) :
    replay (History.tick (g.config f)) (fs.filterMap (event g)) {} = some s.book := by
  induction run with
  | initial => rfl
  | @append a b ys x prior edge ih =>
    have earlier := ih (fun u hu => times u (List.mem_append_left _ hu))
    have actual := reflect valid prior.reachable edge f (times ⟨a,x,b⟩ (by simp))
    rw [List.filterMap_append]
    cases e : event g ⟨a,x,b⟩ with
    | none =>
      rw [e] at actual
      simpa [e,show a.book = b.book from actual] using earlier
    | some z =>
      rw [e] at actual
      simpa [e] using (snoc (a:=z) earlier).trans actual

theorem history (valid : Valid g) (run : Run g s fs) :
    replay (History.tick (g.config (finish fs))) (fs.filterMap (event g)) {} = some s.book :=
  play valid run _ (timing valid run)

theorem paidBefore (valid : Valid g) (run : Run g s fs)
    {i : History.Issue n} (sent : i ∈ s.book.issues) (r : Fin n) {q : Nat}
    (credited : q < i.post.head) : finish fs r q < i.sent :=
  History.covered ((History.valid valid.positive (history valid run)).saved i sent)
    valid.positive r credited

#assert_proof_axioms history
#assert_proof_axioms paidBefore
end ForwardCredit
