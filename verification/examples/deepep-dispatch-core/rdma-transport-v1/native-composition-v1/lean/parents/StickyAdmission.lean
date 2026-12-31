import ScalarPoll
import UsefulAttempts

/-! Two destinations need not respond on the same attempt. Once one
lane has room, it no longer rereads the word while this token waits. -/
namespace Q1.Progress.Extra.Admit

variable {a : Input} {u : Run a} {s : S} {d : D} {n t : Nat}

def Waiting (u : Run a) (s : S) (t n : Nat) :=
  ∀ j, n ≤ j → (u.state j).waiting a (.start s t)

theorem one (wait : Waiting u s t n) (give : u.Offered (.start s t))
    (read : Scalar u (.start s t) (.credit d s) (N9.CoordinatorWindow.Projected.activeLane d))
    (hit : t ∈ a.tokens d s) (room : ∀ j, n ≤ j → a.ticket d s t < (u.state j).heads s d + 4) :
    Eventually (fun j => Allows a s d t (u.state j)) := by
  have can : ∃ i, n ≤ i ∧ Allows a s d t (u.state i) := by
    apply Classical.byContradiction
    intro never
    have miss (i) (hi : n ≤ i) : ¬ Allows a s d t (u.state i) := fun grant =>
      never ⟨i,hi,grant⟩
    have loads : Often (SameTry u (.start s t) (Reads u (.start s t) (.credit d s)
        (N9.CoordinatorWindow.Projected.activeLane d))) := by
      intro k
      obtain ⟨i,hi,late,fire⟩ := Weak.later give (i := n) wait k
      exact ⟨i,late,fire,(demand (wait i hi) hit).mpr (miss i hi)⟩
    obtain ⟨i,hi,⟨fire,_⟩,now⟩ := read loads n
    apply miss (i+1) (by omega)
    rw [u.next,fire]
    exact grant (wait i hi) hit (miss i hi) (room i hi) _ now
  obtain ⟨i,hi,haveIt⟩ := can
  refine ⟨i,?_⟩
  intro j hj
  induction hj with
  | refl => exact haveIt
  | @step k hk ih =>
    rw [u.next]
    exact sticky (wait k (Nat.le_trans hi hk)) ih _ _

theorem mustLack (wait : Waiting u s t n) (give : u.Offered (.start s t))
    (read : ReserveReads u s) :
    ¬ ∀ j, n ≤ j → Tx.fits a s t ((u.state j).heads s) := by
  intro fits
  have each (d : D) : Eventually (fun j => t ∈ a.tokens d s → Allows a s d t (u.state j)) := by
    by_cases hit : t ∈ a.tokens d s
    · obtain ⟨k,allowed⟩ := one wait give (read t d) hit (fun j hj => fits j hj d hit)
      exact ⟨k,fun j hj _ => allowed j hj⟩
    · exact ⟨0,fun _ _ h => (hit h).elim⟩
  obtain ⟨k,together⟩ := Eventually.fin _ each
  obtain ⟨i,late,allow,fire⟩ := Weak.later give (i := n) wait k
  let y := u.state i
  let seen := fun d => u.values i (.credit d s) (N9.CoordinatorWindow.Projected.activeLane d)
  have yes : Tx.fits a s t ((y.tx s).sample a s (y.heads s) t seen) := by
    intro d hit
    have grant : a.ticket d s t < (y.tx s).cache d (Input.warp t) + 4 :=
      together i allow d hit
    simpa only [Tx.sample,ite_eq_right
      (show ¬ (t ∈ a.tokens d s ∧ (y.tx s).cache d (Input.warp t)+4 ≤ a.ticket d s t)
        from fun h => Nat.not_le.mpr grant h.2)] using grant
  have off := (wait (i+1) (by omega)).2.1
  rw [u.next,fire] at off
  have active : t < a.count s ∧ (y.tx s).packed t = false ∧ (y.tx s).prior a s t := wait i late
  simp only [World.advance,Site.tx,ite_true] at off
  change ((y.tx s).attempt a s (y.heads s) (.start t seen)).packed t = false at off
  simp [Tx.attempt,active.1,active.2.1,active.2.2,Tx.reserve,yes] at off

/-- A proof projection only. Packed bits and both lane boards are those of
the run. Replacing the cache by its upper bound does not specify any read. -/
def upper (x : Tx) (head : D → Nat) := {x with cache := fun d _ => head d}

theorem projection (x : Tx) (head seen : D → Nat)
    (active : t < a.count s ∧ x.packed t = false ∧ x.prior a s t)
    (blocked : ¬ Tx.fits a s t head)
    (miss : (x.attempt a s head (.start t seen)).packed t = false) :
    upper (x.attempt a s head (.start t seen)) head =
      (upper x head).attempt a s head (.start t head) := by
  have own : (upper x head).prior a s t := active.2.2
  have work : (upper x head).packed t = false := active.2.1
  have fresh : (upper x head).sample a s head t head = head := by
    funext d
    simp [Tx.sample,upper]
  simp only [Tx.attempt,active.1,active.2.1,active.2.2,work,own,and_self,ite_true,fresh] at miss ⊢
  have off : decide (Tx.fits a s t (x.sample a s head t seen)) = false := by
    simpa only [Tx.reserve,ite_true] using miss
  simp only [Tx.reserve,off,decide_eq_false blocked,upper,ite_self]

theorem mark (x : Tx) (head : D → Nat) (a s t d) :
    upper (x.attempt a s head (.mark t d)) head =
      (upper x head).attempt a s head (.mark t d) := by
  by_cases ok : t ∈ a.tokens d s ∧ x.packed t = true <;> simp [Tx.attempt,upper,ok]

def view (u : Run a) (s : S) (i : Nat) := upper ((u.state i).tx s) ((u.state i).heads s)

theorem tries (read : ReserveReads u s) (schedule : u.Schedules (.pack s)) :
    Tx.Attempts a s (fun i => (u.state i).heads s) (view u s) := by
  have fixed : Fixed (fun i => (u.state i).heads s) :=
    u.settles.of_eq (fun _ _ eq => funext fun d => congrArg (fun q => (q.link d s).applied) eq)
  obtain ⟨k,same⟩ := fixed
  dsimp only at same
  constructor
  · intro t valid n active
    have on : Waiting u s t (max k n) := fun j hj => ⟨valid,active j (by omega)⟩
    have give := schedule (.start s t) (by simp [Work.uses])
    obtain ⟨j,late,fire⟩ := give _ on
    have lack : ¬ Tx.fits a s t ((u.state j).heads s) := by
      intro enough
      apply mustLack on give read
      intro i hi
      rw [same i j (by omega) (by omega)]; exact enough
    have missed := (on (j+1) (by omega)).2.1
    rw [u.next j,fire] at missed
    refine ⟨j,by omega,?_⟩
    dsimp only [view]
    rw [same (j+1) j (by omega) (by omega),u.next,fire]
    simp only [World.advance,Site.tx,ite_true] at missed ⊢
    exact projection _ _ _ (on j late) lack missed
  · intro t d hit n active
    obtain ⟨i,hi,late,site⟩ := Weak.later (schedule (.mark s t d) (by simp [Work.uses]))
      (i := n) (fun j hj => ⟨hit,active j hj⟩) k
    refine ⟨i,hi,?_⟩
    dsimp only [view]
    rw [same (i+1) i (by omega) late,u.next,site]
    simp only [World.advance,Site.tx,ite_true]
    exact mark _ _ _ _ _ _

theorem noPack (flat : Plateau u n) (read : ReserveReads u s)
    (schedule : u.Schedules (.pack s)) : ¬ Ready a (u.cut n) (.pack s) := by
  rintro ⟨off,room⟩
  have ok (i) : (view u s i).Sound a s ((u.state i).heads s) :=
    ⟨fun _ _ => Nat.le_refl _,((u.sound i).tx s).admitted,((u.sound i).tx s).lane⟩
  have grows (i) : (view u s i).Grows (view u s (i+1)) :=
    ⟨((u.move i).jobs s).packed,((u.move i).jobs s).lane⟩
  have space (j) (late : n ≤ j) : ∀ d, ((view u s j).lane d).board.ready < a.total d s →
      ((view u s j).lane d).board.ready < (u.state j).heads s d + 4 := by
    change ∀ d, ((u.cut j).link d s).ready < a.total d s →
      ((u.cut j).link d s).ready < ((u.cut j).link d s).applied + 4
    rw [flat.same _ late]
    exact room
  obtain ⟨k,done⟩ := Tx.finish ok (fun i => (u.sound i).credit s) grows
    (tries read schedule) ⟨n,space⟩
  have yes : (u.cut (max k n)).joined s = true := done _ (Nat.le_max_left _ _)
  rw [flat.same _ (Nat.le_max_right _ _),off] at yes
  contradiction

#assert_proof_axioms one
#assert_proof_axioms mustLack
#assert_proof_axioms projection
#assert_proof_axioms tries
#assert_proof_axioms noPack
end Q1.Progress.Extra.Admit
