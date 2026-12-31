import W2Completed

/-! Independence of all intermediate choices, on the entire dependent
Supplied structure. The equations apply to reindexing one witness. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

private theorem moveTwice {g : Graph} {l t r : Safe.Plan} (z : Capture g l)
    (a : l = t) (b : t = r) (c : l = r) : move (move z a) b = move z c := by
  cases a
  cases b
  rfl

variable {B : Launch} {v : Pair.Trace B} {n m k : Nat}
  {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
  {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}

private theorem ext (q z : Supplied u fit h done) (s : q.source = z.source)
    (r : HEq q.placed.received z.placed.received) (o : HEq q.observers.host z.observers.host) :
    q = z := by
  rcases q with ⟨a,⟨i,x,y⟩,⟨w,j,b⟩,c⟩
  rcases z with ⟨a',⟨i',x',y'⟩,⟨w',j',b'⟩,c'⟩
  dsimp only at s r o
  subst a'
  have eq := eq_of_heq r
  subst i'
  have agree := eq_of_heq o
  subst w'
  rfl

variable (q : Supplied u fit h done)
    (p : Q1.Progress.Evening.Provider v m) (s : v.Finished m)
    (r : Q1.Progress.Evening.Provider v k) (t : v.Finished k)

theorem identity : reindex q h done = q := by
  refine ext (reindex q h done) q rfl ?_ HEq.rfl
  apply heq_of_eq
  funext d
  rfl

theorem compose : reindex (reindex q p s) r t = reindex q r t := by
  refine ext (reindex (reindex q p s) r t) (reindex q r t) rfl ?_ HEq.rfl
  apply heq_of_eq
  funext d
  exact moveTwice (q.placed.received d) (W2Cut.planEq u fit h done p s d)
    (W2Cut.planEq u fit p s r t d) (W2Cut.planEq u fit h done r t d)

theorem inverse : reindex (reindex q p s) h done = q :=
  (compose q p s h done).trans (identity q)

#assert_proof_axioms identity
#assert_proof_axioms compose
#assert_proof_axioms inverse
#print axioms compose
end Q1.Progress.Output.Dispatch.W2
