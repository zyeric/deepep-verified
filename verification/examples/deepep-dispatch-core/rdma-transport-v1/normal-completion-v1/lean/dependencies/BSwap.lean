import BPublic

/-! Adjacent choices on distinct channels commute as state transitions.
Their global-clock histories do not commute. All offers are retained,
including lane samples. -/
namespace Q1.Progress.Native.Joint.Swap
variable {B : Launch} {v w : Pair.Trace B} {x : Pair.State} {a b : Choice} {c : D} {i : Nat}

def one (B : Launch) (o : Choice) (x : Pair.State) : Pair.State :=
  fun d => let k := o.atChannel d; (x d).advance (B.slice d) k.site ((x d).values (B.slice d) k)

theorem step (B : Launch) (o : Choice) (x : Pair.State) :
    Pair.tick B o x = some (one B o x) := rfl

theorem sameInput {y : Pair.State} (eq : x c = y c) :
    one B a x c = one B a y c := by simp only [one,eq]

theorem unchanged (other : a.channel ≠ c) : one B a x c = x c :=
  Pair.isolated (step B a x) c other

theorem commute (B : Launch) (x : Pair.State) (diff : a.channel ≠ b.channel) :
    one B a (one B b x) = one B b (one B a x) := by
  funext d
  by_cases first : a.channel = d
  · have off : b.channel ≠ d := fun eq => diff (first.trans eq.symm)
    rw [unchanged off]
    exact sameInput (unchanged off)
  · rw [unchanged first]
    exact sameInput (unchanged first).symm

theorem runOne (v : Pair.Trace B) (i) :
    one B (v.offer i) (v.state i) = v.state (i+1) := Option.some.inj (v.step i)

def offers (v : Pair.Trace B) (i n : Nat) :=
  if n = i then v.offer (i+1) else if n = i+1 then v.offer i else v.offer n

def states (v : Pair.Trace B) (i n : Nat) :=
  if n = i+1 then one B (v.offer (i+1)) (v.state i) else v.state n

theorem valid (v : Pair.Trace B) (i : Nat)
    (diff : (v.offer i).channel ≠ (v.offer (i+1)).channel) (n : Nat) :
    Pair.tick B (offers v i n) (states v i n) = some (states v i (n+1)) := by
  rw [step]
  by_cases first : n = i
  · subst n
    simp [offers,states]
  by_cases second : n = i+1
  · subst n
    simp only [offers,states,first,ite_false,ite_true,Nat.succ_ne_self]
    rw [commute B _ diff,runOne,runOne]
  have away : n+1 ≠ i+1 := by omega
  simp only [offers,states,first,second,away,ite_false,runOne]

def swap (v : Pair.Trace B) (i : Nat) (diff : (v.offer i).channel ≠ (v.offer (i+1)).channel) :
    Pair.Trace B :=
  { state := states v i
    offer := offers v i
    origin := by rw [states,ite_eq_right (by omega)]; exact v.origin
    step := valid v i diff }

structure Swapped (v w : Pair.Trace B) (i : Nat) : Prop where
  distinct : (v.offer i).channel ≠ (v.offer (i+1)).channel
  choices : ∀ n, w.offer n = offers v i n
  worlds : ∀ n, w.state n = states v i n

theorem made (v : Pair.Trace B) (diff : (v.offer i).channel ≠ (v.offer (i+1)).channel) :
    Swapped v (swap v i diff) i := ⟨diff,fun _ => rfl,fun _ => rfl⟩

theorem Swapped.before (h : Swapped v w i) {n} (early : n ≤ i) : w.state n = v.state n := by
  rw [h.worlds,states,ite_eq_right (by omega)]

theorem Swapped.after (h : Swapped v w i) {n} (late : i+2 ≤ n) : w.state n = v.state n := by
  rw [h.worlds,states,ite_eq_right (by omega)]

theorem Swapped.atFirst (h : Swapped v w i) (active : (v.offer i).channel = c) :
    w.state (i+1) c = v.state i c ∧ w.state (i+2) c = v.state (i+1) c := by
  have off : (v.offer (i+1)).channel ≠ c := fun eq => h.distinct (active.trans eq.symm)
  rw [h.worlds (i+1),states,ite_eq_left rfl,h.after (Nat.le_refl _)]
  exact ⟨unchanged off,Pair.isolated (v.step (i+1)) c off⟩

#assert_proof_axioms step
#assert_proof_axioms sameInput
#assert_proof_axioms unchanged
#assert_proof_axioms commute
#assert_proof_axioms runOne
#assert_proof_axioms valid
#assert_proof_axioms made
#assert_proof_axioms Swapped.before
#assert_proof_axioms Swapped.after
#assert_proof_axioms Swapped.atFirst
end Q1.Progress.Native.Joint.Swap
