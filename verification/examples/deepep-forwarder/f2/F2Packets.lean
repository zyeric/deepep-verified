import F2Port
import F2Origin

namespace ForwardCredit
open CommVerify CommVerify.Readers

variable {n : Nat} {g : Spec n} {s t : State n} {fs : List (Frame n)} {op : Action n}

/-- A sender releases several consecutive tickets as one transport
submission. The interior single-ticket steps cannot interleave here. -/
def release (s : State n) (k : Nat) : State n :=
  {s with ready := s.ready + k, now := s.now + k}

theorem releaseMany (run : Run g s fs) (k : Nat) (available : s.ready + k ≤ longest g s) :
    ∃ block, Run g (release s k) (fs ++ block) ∧
      block.map Reuse.Frame.action = List.replicate k (.advance : Action n) := by
  induction k with
  | zero => exact ⟨[],by simpa [release] using run,rfl⟩
  | succ k ih =>
    obtain ⟨xs,prior,labels⟩ := ih (by omega)
    have full := (readyIff.mp (show s.ready+k < longest g s by omega)).2 _ (Nat.le_refl _)
    have step : Step g (release s k) .advance (release s (k+1)) := .advance full
    refine ⟨xs ++ [⟨release s k,.advance,release s (k+1)⟩],?_,?_⟩
    · rw [←List.append_assoc]
      exact prior.append step
    · rw [List.map_append,labels,List.replicate_succ']
      rfl

def next (g : Spec n) (atTicket : Nat) := min (atTicket+2) g.count

/-- Full pairs except for an odd final singleton. This provides the
finite block accepted by the core for a progress consumer's send step.
It does not require any eventual deliveries. -/
theorem submit (run : Run g s fs) (left : s.ready < g.count)
    (available : next g s.ready ≤ longest g s) :
    ∃ k block, (k = 2 ∨ k = 1 ∧ s.ready+1 = g.count) ∧
    Run g (release s k) (fs ++ block) ∧
    block.map Reuse.Frame.action = List.replicate k (.advance : Action n) ∧
    (port g (release s k)).sent = next g s.ready ∧
    (port g (release s k)).ready = (port g s).ready ∧
    (port g (release s k)).published = (port g s).published := by
  let k := next g s.ready - s.ready
  have size : k = 2 ∨ k = 1 ∧ s.ready+1 = g.count := by unfold k next; omega
  have target : s.ready + k = next g s.ready := by unfold k next; omega
  obtain ⟨block,valid,labels⟩ := releaseMany run k (target ▸ available)
  exact ⟨k,block,size,valid,labels,target,rfl,rfl⟩

theorem deliver (left : s.published < g.count) (inFlight : next g s.published ≤ s.ready) :
    ∃ t, Step g s (.post (next g s.published)) t ∧
      (port g t).published = next g s.published ∧
      (port g t).sent = (port g s).sent ∧ (port g t).ready = (port g s).ready :=
  ⟨_,.post (by unfold next; omega) inFlight,rfl,rfl,rfl⟩

private theorem mark {i : Nat} (edge : Step g s op t)
    (absent : ¬ s.installed i = true) (here : t.installed i = true) :
    ∃ w, op = .land w i := by
  cases edge with
  | @land w j _ _ _ =>
    by_cases eq : i = j
    · exact ⟨w,by rw [eq]⟩
    exact False.elim (absent (by simpa [eq] using here))
  | _ => exact False.elim (absent here)

/-- Each ready ticket refers to an actual action of the same run.
Neither a buffer value nor the number of completed packs is a witness. -/
theorem installation (run : Run g s fs) {i : Nat} (ready : i < (port g s).ready) :
    ∃ j : Fin fs.length, ∃ w, (fs.get j).action = .land w i ∧
      (fs.get j).before.now = j.val ∧ (fs.get j).before.installed i = false ∧
      (fs.get j).after.installed i = true := by
  obtain ⟨j,lo,hi⟩ := firstCross run (fun t => t.installed i = true)
    (by simp [initial]) ((readyIff.mp ready).2 i (Nat.le_refl _))
  obtain ⟨w,ev⟩ := mark (run.edge_at j) lo hi
  exact ⟨j,w,ev,timeAt run j,Bool.eq_false_iff.mpr lo,hi⟩

#assert_proof_axioms releaseMany
#assert_proof_axioms submit
#assert_proof_axioms deliver
#assert_proof_axioms installation
end ForwardCredit
