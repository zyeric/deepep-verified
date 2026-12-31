import F2Coherent
import F2Packets

/-! Locate the installation, posting and positive tail observation that
can justify one actual read. No load is invented for a cache hit. -/
namespace ForwardCredit
open CommVerify
open N9.ForwarderBatch (Event BatchBounds reached_invariant)

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)}
  {r : Fin n} {q k : Nat} {a b : Fin fs.length} {w u : Warp} {kind : Use}

namespace Cut
def lift (b : Fin fs.length) (i : Fin (fs.take b.val).length) : Fin fs.length :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by simp)⟩

theorem prior (i : Fin (fs.take b.val).length) : (lift b i).val < b.val :=
  Nat.lt_of_lt_of_le i.isLt (by simp)

theorem frame (i : Fin (fs.take b.val).length) :
    (fs.take b.val).get i = fs.get (lift b i) := by
  simp [lift,List.get_eq_getElem]

theorem inside (lt : a.val < b.val) : ∃ i, lift b i = a := by
  have h : a.val < (fs.take b.val).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt b.isLt)]
    exact lt
  exact ⟨⟨a.val,h⟩,rfl⟩
end Cut

private theorem marks (step : Step g s (.land w q) t) :
    s.installed q = false ∧ t.installed q = true := by
  cases step with
  | land _ fresh _ => exact ⟨fresh,by simp⟩

theorem uniqueLand (run : Run g s fs)
    (left : (fs.get a).action = .land w q) (right : (fs.get b).action = .land u q) :
    a = b ∧ w = u := by
  have monotone {v z : State n} {op : Action n} (_ : Reached g v) (edge : Step g v op z) :
      (v.installed q).toNat ≤ (z.installed q).toNat := by
    cases edge with
    | @land _ i _ _ _ =>
      by_cases eq : q = i
      · subst i; simp; cases v.installed q <;> decide
      · simp [eq]
    | _ => exact Nat.le_refl _
  have l := run.edge_at a
  have h := run.edge_at b
  rw [left] at l
  rw [right] at h
  rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
  · have bad := between run (fun z => (z.installed q).toNat) monotone lt
    rw [(marks l).2,(marks h).1] at bad
    contradiction
  · obtain rfl := Fin.ext eq
    exact ⟨rfl,(Action.land.inj (left.symm.trans right)).1⟩
  · have bad := between run (fun z => (z.installed q).toNat) monotone gt
    rw [(marks h).2,(marks l).1] at bad
    contradiction

theorem beforePost (valid : Valid g) (run : Run g s fs)
    (sent : (fs.get b).action = .post k) (lt : q < k) :
    ∃ a : Fin fs.length, a.val < b.val ∧ ∃ w, (fs.get a).action = .land w q := by
  have edge := run.edge_at b
  rw [sent] at edge
  have available : k ≤ (fs.get b).before.ready := by
    generalize (fs.get b).after = t at edge
    cases edge; assumption
  have prior := run.before_at b
  have ready := (readyBound (invariant valid prior.reachable)).1
  obtain ⟨i,w,op,_⟩ := installation prior (i:=q) (Nat.lt_of_lt_of_le lt
    (Nat.le_trans available ready))
  exact ⟨Cut.lift b i,Cut.prior i,w,by rwa [← Cut.frame]⟩

private theorem inside {op : Action n} (valid : Valid g) (run : Reached g s)
    (step : Step g s op t) (tag : Named g r q kind op) (reads : kind ≠ .wait) :
    q < (s.lane r).rdmaTail g.key.source := by
  have inv := reached_invariant ((invariant valid run).localRun r)
  cases kind with
  | metadata =>
    obtain ⟨slot,mask,rfl⟩ := tag
    cases step with
    | reader edge _ =>
      generalize h : Event.inspect _ _ _ _ = e at edge
      cases edge with
      | @inspect batch pos lt =>
        obtain ⟨col,ord,_⟩ := Event.inspect.inj h
        have bd : BatchBounds (s.lane r) batch 0 := by
          simpa [N9.ForwarderBatch.State.batchBounds,pos] using inv.bounds
        rw [col,ord]
        exact Nat.lt_of_lt_of_le lt bd.fromTail
      | _ => contradiction
  | copy =>
    obtain ⟨slot,rfl⟩ := tag
    cases step with
    | reader edge _ =>
      generalize h : Event.copyToNvl _ _ _ = e at edge
      cases edge with
      | @copy batch pos _ =>
        obtain ⟨col,ord,_⟩ := Event.copyToNvl.inj h
        have bd : BatchBounds (s.lane r) batch 1 := by
          simpa [N9.ForwarderBatch.State.batchBounds,pos] using inv.bounds
        rw [col,ord]
        exact Nat.lt_of_succ_le (Nat.le_trans bd.cursor bd.fromTail)
      | _ => contradiction
  | wait => contradiction

def Held (g : Spec n) (fs : List (Frame n)) (r : Fin n) (c a : Fin fs.length) :=
  ∀ j k, j.val < a.val → (fs.get j).action = Tails.load g r k → j.val ≤ c.val

theorem fromPoll (valid : Valid g) (run : Run g s fs)
    (use : Named g r q kind (fs.get a).action) (reads : kind ≠ .wait) :
    ∃ j : Fin fs.length, ∃ k, j.val < a.val ∧ q < k ∧
      (fs.get j).action = Tails.load g r k ∧ Held g fs r j a := by
  have bound := inside valid (run.before_at a).reachable (run.edge_at a) use reads
  obtain ⟨i,ev,last⟩ := Tails.cachedOrigin (run.before_at a) (Nat.lt_of_le_of_lt (Nat.zero_le _) bound)
  refine ⟨Cut.lift a i,_,Cut.prior i,bound,by rwa [← Cut.frame],?_⟩
  intro j k lt seen
  obtain ⟨l,rfl⟩ := Cut.inside lt
  exact last l k (by rwa [Cut.frame])

#assert_proof_axioms uniqueLand
#assert_proof_axioms beforePost
#assert_proof_axioms fromPoll
end ForwardCredit
