import CacheLife
namespace N9.Handoff.Cache
open CommVerify N9.Batching

structure Sample where
  kind : Nat
  lo : Nat
  hi : Nat
  sample : Nat

def plan (n : Nat) : Policy := ⟨n,1,false⟩

-- Posts include empty publications. Sampling an older head is legal.
def project (n : Nat) (a : Sample) (s : Ring) : Option Ring :=
  if a.kind = 0 then
    if a.lo = s.tail ∧ a.sample ≤ s.head ∧ s.tail+2 ≤ 4+a.sample ∧
        a.lo ≤ a.hi ∧ a.hi ≤ a.lo+2 ∧ a.hi ≤ n then
      some (push (plan n) s (a.hi-a.lo))
    else none
  else
    if a.kind = 1 ∧ a.lo = s.done ∧ s.done < a.hi ∧ a.hi ≤ s.tail ∧ a.sample = a.hi then
      some (pull (plan n) s a.hi)
    else none

theorem refines {n : Nat} {a : Sample} {s t : Ring} (ok : project n a s = some t) :
    Step (plan n) s t := by
  unfold project at ok
  split at ok <;> split at ok <;> try contradiction
  · rename_i legal
    cases ok
    obtain ⟨_,seen,room,_,_,_⟩ := legal
    exact .send seen room (by omega) (by simp [plan]; omega)
  · rename_i legal
    cases ok
    exact .receive legal.2.2.1 legal.2.2.2.1

def pass (n : Nat) (xs : List Sample) :=
  match replay (project n) xs empty with
  | some r => r.tail == n && r.head == n && r.done == n
  | none => false

theorem projected {n : Nat} {xs : List Sample} (ok : pass n xs = true) :
    ∃ r, Reachable (Step (plan n)) empty r ∧ Sound (plan n) r ∧
      r.tail = n ∧ r.head = n ∧ r.done = n := by
  unfold pass at ok
  cases h : replay (project n) xs empty with
  | none => simp [h] at ok
  | some r =>
    have joint := replay_reachable (project n) .initial h
    have reach : Reachable (Step (plan n)) empty r := by
      apply joint.invariant (inv:=Reachable (Step (plan n)) empty) .initial
      rintro _ _ ⟨act,step⟩ prev
      exact prev.step (refines step)
    refine ⟨r,reach,reachable (by simp [Policy.valid,plan]) reach,?_⟩
    simpa [h,and_assoc] using ok

#assert_proof_axioms projected
end N9.Handoff.Cache
