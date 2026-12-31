import VPlan

/-! The repair block changes detailed scanner state, never the work cut. -/
namespace Q1.Progress.Viability
variable {a : Input} {u : Run a} {m : Mode} {d : D} {n i k : Nat}

theorem fields {b : Scanner} (p o) (lo : b.cursor < 8) :
    (b.tick p o).issued = b.issued ∧ (b.tick p o).exited = b.exited := by
  cases live : b.exited <;> cases f : b.flags <;>
    simp [Scanner.tick,lo,live,f,Scanner.observe,Scanner.visit]

theorem cutQuiet (site : u.site i = .scan d) (inside : Interior u i) :
    u.cut (i+1) = u.cut i := by
  have scan (e : D) :
      ((u.state (i+1)).scan e).issued = ((u.state i).scan e).issued ∧
      ((u.state (i+1)).scan e).exited = ((u.state i).scan e).exited := by
    by_cases hit : u.site i = .scan e
    · rw [scanAt hit]
      exact fields _ _ (inside e hit)
    rw [scanStable hit]
    exact ⟨rfl,rfl⟩
  have tx : (u.state (i+1)).tx = (u.state i).tx := by rw [u.next,site]; rfl
  have wire : (u.state (i+1)).wire = (u.state i).wire := by
    funext e s
    have eq := (scan e).1
    rw [u.next,site] at eq ⊢
    simp only [World.advance] at eq ⊢
    rw [eq]
    simp [Site.wire,Wire.attempt,Wire.credit]
  unfold Run.cut World.cut
  rw [scanPorts site]
  have issued (e) := (scan e).1
  have exited (e) := (scan e).2
  simp only [World.ready,World.heads,World.tails,tx,wire,issued,exited]

theorem FixedBlock.flat (b : FixedBlock m u d n k) (lo : n ≤ i) (hi : i ≤ n+k) :
    u.cut i = u.cut n := by
  induction lo with
  | refl => rfl
  | @step j le ih =>
    have h := b.moves j le hi
    exact (cutQuiet h.1 h.2.1).trans (ih (by omega))

#assert_proof_axioms cutQuiet
#assert_proof_axioms FixedBlock.flat
end Q1.Progress.Viability
