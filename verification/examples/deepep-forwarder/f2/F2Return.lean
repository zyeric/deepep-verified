import F2Peer

namespace ForwardCredit.Peer
open CommVerify CommVerify.Readers
open N9.Batching (Policy Ring pull push)
open N9.ForwarderBatch (Source Event)

variable {n : Nat} {g : Spec n} {r : Fin n} {p : Policy} {s t : Pair n}
  {fs : List (Record n)} {q h : Nat} {a : Role n}

private theorem crossed (run : Prefix g r p s fs) (P : Pair n → Prop)
    (empty : ¬ P ⟨initial g,N9.Batching.empty⟩) (final : P s) :
    ∃ j : Fin fs.length, ¬ P (fs.get j).before ∧ P (fs.get j).after := by
  induction run with
  | initial => contradiction
  | @append u v xs x _ _ ih =>
    by_cases earlier : P u
    · obtain ⟨j,atJ⟩ := ih earlier
      refine ⟨⟨j.val,by simp;omega⟩,?_⟩
      simpa [List.get_eq_getElem,List.getElem_append_left j.isLt] using atJ
    exact ⟨⟨xs.length,by simp⟩,by simpa using And.intro earlier final⟩

theorem unchanged (r : Fin n) (p : Policy) (u : Ring) (x : Action n) :
    (Announce r p u x).done = u.done ∧ (Announce r p u x).head = u.head := by
  cases x with
  | reader j e => cases e <;> first | exact ⟨rfl,rfl⟩ | simp [Announce]; split <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

/-- A completed batch can cover more than one output. An acknowledgement
may be deferred until a later batch. -/
def Consumed (fs : List (Record n)) (q : Nat) :=
  ∃ j : Fin fs.length, ∃ k, (fs.get j).action = .receive k ∧
    (fs.get j).before.output.done ≤ q ∧ q < k ∧ k ≤ (fs.get j).before.output.tail

theorem consumed (run : Prefix g r p s fs) (done : q < s.output.done) : Consumed fs q := by
  obtain ⟨j,before,after⟩ := crossed run (fun z => q < z.output.done) (by simp [N9.Batching.empty]) done
  refine ⟨j,?_⟩
  have edge := run.edge_at j
  generalize (fs.get j).before = u at *
  generalize (fs.get j).after = v at *
  generalize (fs.get j).action = x at *
  cases edge with
  | @upstream a b op c _ _ =>
    rw [show (Announce r p c op).done = _ from (unchanged r p c op).1] at after
    contradiction
  | @receive a c k _ ready =>
    change q < (pull p c k).done at after
    unfold pull at after
    split at after <;> exact ⟨k,rfl,Nat.le_of_not_gt before,after,ready⟩

private theorem loaded (step : Act g r p s a t) (now : (t.input.lane r).nvlHead = h)
    (new : (s.input.lane r).nvlHead ≠ h) :
    a = .upstream (.reader r (.readNvlHead h)) ∧ h ≤ s.output.head := by
  cases step with
  | upstream edge supply =>
    cases edge with
    | @reader j e u localStep _ =>
      by_cases same : r = j
      · subst j
        have eq : u.nvlHead = h := by simpa [State.forward] using now
        cases localStep with
        | @readNvlHead k _ _ _ =>
          exact ⟨by rw [←eq],eq ▸ supply rfl⟩
        | _ => exact False.elim (new eq)
      exact False.elim (new (by simpa [State.forward,same] using now))
    | _ => exact False.elim (new now)
  | receive => exact False.elim (new now)

theorem headRead (run : Prefix g r p s fs) (pos : 0 < h) (cached : (s.input.lane r).nvlHead = h) :
    ∃ j : Fin fs.length, (fs.get j).action = .upstream (.reader r (.readNvlHead h)) ∧
      h ≤ (fs.get j).before.output.head := by
  obtain ⟨j,lo,hi⟩ := crossed run (fun z => (z.input.lane r).nvlHead = h)
    (fun eq => Nat.ne_of_lt pos eq) cached
  exact ⟨j,loaded (run.edge_at j) hi lo⟩

/-- A prior real credit announcement is enough to support the sample.
An interval head is deliberately weaker than an exact read-from key. -/
theorem announced (run : Prefix g r p s fs) (enough : q < s.output.head) :
    ∃ j : Fin fs.length, ∃ k, (fs.get j).action = .receive k ∧
      (fs.get j).before.output.head ≤ q ∧ q < k ∧
      p.notify (fs.get j).before.output.head k = true ∧
      (fs.get j).after.output.head = k := by
  obtain ⟨j,lo,hi⟩ := crossed run (fun z => q < z.output.head) (by simp [N9.Batching.empty]) enough
  refine ⟨j,?_⟩
  have edge := run.edge_at j
  generalize (fs.get j).before = u at *
  generalize (fs.get j).after = v at *
  generalize (fs.get j).action = x at *
  cases edge with
  | @upstream a b op c _ _ =>
    change q < (Announce r p c op).head at hi
    rw [(unchanged r p c op).2] at hi
    exact False.elim (lo hi)
  | @receive a c k _ ready =>
    change q < (pull p c k).head at hi
    by_cases yes : p.notify c.head k
    · exact ⟨k,rfl,Nat.le_of_not_gt lo,by simpa [pull,yes] using hi,yes,by simp [pull,yes]⟩
    exact False.elim (lo (by simpa [pull,yes] using hi))

def Released (r : Fin n) (p : Policy) (fs : List (Record n)) (h q : Nat) :=
  ∃ j : Fin fs.length, (fs.get j).action = .upstream (.reader r (.readNvlHead h)) ∧
    h ≤ (fs.get j).before.output.head ∧ Consumed (fs.take j.val) q ∧
    ∃ l : Fin fs.length, l.val < j.val ∧
      ∃ k, (fs.get l).action = .receive k ∧ q < k ∧
        p.notify (fs.get l).before.output.head k = true ∧ (fs.get l).after.output.head = k

/-- Pay for the next peer slot at the actual copy issue. This grant is
separate from the per-source input grant. It uses the receiver's done
action under the batching contract, never a tail as a completion. -/
theorem grant (layout : Layout g r p) (run : Prefix g r p s fs)
    {src : Source} {i slot : Nat}
    (copy : Act g r p s (.upstream (.reader r (.copyToNvl src i slot))) t) :
    let row := s.input.lane r
    slot = row.nvlTail % 4 ∧ row.nvlTail = Nvl.count (g.lane r) 0 row + Nvl.count (g.lane r) 1 row ∧
    RingProtocol.Grant 4 row.nvlTail row.nvlHead (Released r p fs row.nvlHead) := by
  intro row
  have edge : Step g s.input (.reader r (.copyToNvl src i slot)) t.input := by
    cases copy with
    | upstream step _ => exact step
  have space : slot = row.nvlTail % 4 ∧ row.nvlTail - row.nvlHead < 4 := by
    have localRun := (invariant layout.valid (project run).reachable).localRun r
    dsimp only [row]
    generalize s.input = a at edge localRun ⊢
    generalize t.input = b at edge
    cases edge with
    | reader localStep _ =>
      generalize link : Event.copyToNvl _ _ _ = e at localStep
      cases localStep with
      | copy phase _ =>
        have eq := (Event.copyToNvl.inj link).2.2
        rw [layout.cap] at eq
        have room := (Nvl.room localRun (layout.valid.well r) phase).2.2.2
        rw [layout.cap] at room
        exact ⟨eq,room⟩
      | _ => contradiction
  refine ⟨space.1,Nvl.total (layout.valid.well r)
    ((invariant layout.valid (project run).reachable).localRun r),space.2,?_⟩
  intro q _ earlier
  obtain ⟨j,site,head⟩ := headRead run (Nat.lt_of_le_of_lt (Nat.zero_le _) earlier) rfl
  have before := run.before_at j
  have current := (safe layout before).1
  have funded := Nat.lt_of_lt_of_le earlier head
  obtain ⟨l,k,receipt,_,gt,post,arrival⟩ := announced before funded
  have lt : l.val < j.val := Nat.lt_of_lt_of_le l.isLt (by simp)
  exact ⟨j,site,head,consumed before (Nat.lt_of_lt_of_le funded current.returned),
    ⟨l.val,Nat.lt_trans lt j.isLt⟩,lt,k,by
      simpa [List.get_eq_getElem] using And.intro receipt (And.intro gt (And.intro post arrival))⟩

#assert_proof_axioms consumed
#assert_proof_axioms headRead
#assert_proof_axioms announced
#assert_proof_axioms grant
end ForwardCredit.Peer
