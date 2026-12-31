import MNSource
import BWire

/-! Native commit payloads read from pre-state objects. No proof
of eventual FIFO delivery, fairness, or source validity is needed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Writes
open DeepEPWindow32
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
variable {a : Input} {u : Run a} {i x : Nat} {d : D} {s : S}

/-- The successful report operation returns the new bitmap state.
The ready prefix can jump over several previously installed bits. -/
def Reports (p : Lane) (j x : Nat) :=
  ¬ p.board.covers j ∧ p.held = some j ∧
    ∃ b, originalReport p.board j = some b ∧ b.ready = x

theorem reportOfIncrease {p : Lane} {j : Nat}
    (up : p.board.ready < (p.mark j).board.ready) :
    Reports p j (p.mark j).board.ready := by
  by_cases full : p.board.covers j
  · simp [Lane.mark,full] at up
  refine ⟨full,?_⟩
  cases held : p.held with
  | none => simp [Lane.mark,full,held] at up
  | some k =>
    by_cases eq : k = j
    · subst k
      cases go : originalReport p.board j with
      | none => simp [Lane.mark,full,held,go] at up
      | some b => exact ⟨rfl,b,rfl,by simp [Lane.mark,full,held,go]⟩
    simp [Lane.mark,full,held,eq] at up

theorem Reports.value {p : Lane} {j : Nat} (hit : Reports p j x) :
    (p.mark j).board.ready = x := by
  obtain ⟨missing,held,b,result,rfl⟩ := hit
  simp [Lane.mark,missing,held,result]

def Ready (u : Run a) (d : D) (s : S) (i x : Nat) :=
  ∃ t, u.site i = .mark s t d ∧ t ∈ a.tokens d s ∧ ((u.state i).tx s).packed t = true ∧
    Reports (((u.state i).tx s).lane d) (a.ticket d s t) x

theorem readyUp (up : (u.state i).ready d s < (u.state (i+1)).ready d s) :
    Ready u d s i ((u.state (i+1)).ready d s) := by
  let b := (u.state i).tx s
  let op := (u.site i).tx (u.values i) s
  have after : (u.state (i+1)).ready d s =
      ((b.attempt a s ((u.state i).heads s) op).lane d).board.ready := by rw [u.next]; rfl
  rw [after] at up ⊢
  change (b.lane d).board.ready < _ at up
  have moved : ∃ t, op = .mark t d ∧ t ∈ a.tokens d s ∧ b.packed t = true := by
    clear after
    generalize op = job at up ⊢
    cases job with
    | rest => exact (Nat.lt_irrefl _ up).elim
    | start t =>
      simp only [Tx.attempt] at up
      split at up <;> exact (Nat.lt_irrefl _ up).elim
    | mark t e =>
      simp only [Tx.attempt] at up
      split at up
      · rename_i ok
        by_cases same : d = e
        · subst e
          exact ⟨t,rfl,ok⟩
        simp [same] at up
      exact (Nat.lt_irrefl _ up).elim
  obtain ⟨t,job,ok,packed⟩ := moved
  have site : u.site i = .mark s t d := by
    change (u.site i).tx (u.values i) s = .mark t d at job
    cases h : u.site i <;> simp [h,Site.tx] at job
    all_goals (try split at job) <;> simp_all
  refine ⟨t,site,ok,packed,?_⟩
  have active : t ∈ a.tokens d s ∧ b.packed t = true := ⟨ok,packed⟩
  simp only [job,Tx.attempt,ite_eq_left active,ite_true] at up ⊢
  exact reportOfIncrease up

theorem Ready.value (hit : Ready u d s i x) :
    (u.state (i+1)).ready d s = x := by
  obtain ⟨t,site,member,packed,payload⟩ := hit
  have gate := And.intro member packed
  rw [u.next,site]
  simpa [World.ready,World.advance,Site.tx,Tx.attempt,gate,member,packed] using payload.value

def Applied (u : Run a) (d : D) (s : S) (i x : Nat) :=
  u.site i = .apply d s ∧ ∃ tail, ((u.state i).wire d s).grants = x :: tail

def Delivered (u : Run a) (d : D) (s : S) (i x : Nat) :=
  u.site i = .deliver d s ∧ ∃ tail, ((u.state i).wire d s).data = x :: tail

theorem appliedUp (up : (u.state i).heads s d < (u.state (i+1)).heads s d) :
    Applied u d s i ((u.state (i+1)).heads s d) := by
  obtain ⟨site,q⟩ := (Native.frame (u.reached i) (u.step i)).applied (d := d) (s := s) up
  exact ⟨site,_,q⟩

theorem Applied.value (hit : Applied u d s i x) : (u.state (i+1)).heads s d = x := by
  obtain ⟨site,tail,q⟩ := hit
  rw [u.next,site]
  simp [World.advance,World.heads,Site.wire,Wire.attempt,q]

theorem deliveredUp (up : (u.state i).tails d s < (u.state (i+1)).tails d s) :
    Delivered u d s i ((u.state (i+1)).tails d s) := by
  obtain ⟨site,q⟩ := (Native.frame (u.reached i) (u.step i)).published up
  exact ⟨site,_,q⟩

theorem Delivered.value (hit : Delivered u d s i x) : (u.state (i+1)).tails d s = x := by
  obtain ⟨site,tail,q⟩ := hit
  rw [u.next,site]
  simp [World.advance,World.tails,Site.wire,Wire.attempt,q]

#assert_proof_axioms reportOfIncrease
#assert_proof_axioms Reports.value
#assert_proof_axioms readyUp
#assert_proof_axioms Ready.value
#assert_proof_axioms appliedUp
#assert_proof_axioms Applied.value
#assert_proof_axioms deliveredUp
#assert_proof_axioms Delivered.value

end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Writes
