import SubmitVisibility

/-! Visibility obligations at an individual, actually attempted load.
Nothing here asks for a successful iteration, a given number of attempts,
a completed pass or a service property. -/
namespace Q1.Progress.Extra

def Often (P : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ P i
def Recurs {α : Type} (f : Nat → α) (x : α) := Often (fun i => f i = x)

namespace Often
variable {P Q : Nat → Prop}
theorem weaken (h : Often P) (f : ∀ i, P i → Q i) : Often Q := by
  intro n
  obtain ⟨i,hi,hp⟩ := h n
  exact ⟨i,hi,f i hp⟩

theorem eventually (h : Often P) (e : Eventually Q) : Often (fun i => P i ∧ Q i) := by
  obtain ⟨k,hq⟩ := e
  intro n
  obtain ⟨i,hi,hp⟩ := h (max k n)
  exact ⟨i,by omega,hp,hq i (by omega)⟩

theorem notOften (h : ¬ Often P) : Eventually (fun i => ¬ P i) := by
  apply Classical.byContradiction
  intro never
  apply h
  intro n
  exact Classical.byContradiction fun none => never ⟨n,fun i hi p => none ⟨i,hi,p⟩⟩
end Often

/-- A finite coloring is used only to find one recurrent local state.
The evolution of this state need not stabilize. -/
def Colors {α : Type} (f : Nat → α) :=
  ∀ P : Nat → Prop, Often P → ∃ x, Often (fun i => P i ∧ f i = x)

namespace Colors
variable {α β : Type} {f : Nat → α} {g : Nat → β} {n : Nat}
theorem member (h : Colors f) : ∃ x, Recurs f x := by
  obtain ⟨x,hx⟩ := h (fun _ => True) (fun n => ⟨n,Nat.le_refl _,trivial⟩)
  exact ⟨x,hx.weaken fun _ e => e.2⟩

theorem ofEq (h : Colors f) (eq : ∀ i j, f i = f j → g i = g j) : Colors g := by
  intro p hp
  obtain ⟨x,hx⟩ := h p hp
  obtain ⟨j,_,_,key⟩ := hx 0
  exact ⟨g j,hx.weaken fun i e => ⟨e.1,eq i j (e.2.trans key.symm)⟩⟩

theorem pair (h : Colors f) (l : Colors g) : Colors (fun i => (f i,g i)) := by
  intro p hp
  obtain ⟨x,hx⟩ := h p hp
  obtain ⟨y,hy⟩ := l _ hx
  exact ⟨(x,y),hy.weaken fun _ e => ⟨e.1.1,Prod.ext e.1.2 e.2⟩⟩

theorem fixed (h : Fixed f) : Colors f := by
  obtain ⟨k,eq⟩ := h
  exact fun _ hp => ⟨f k,hp.eventually ⟨k,fun i hi => eq i k hi (Nat.le_refl _)⟩⟩

theorem fin (f : Nat → Fin n) : Colors f := by
  intro p hp
  apply Classical.byContradiction
  intro no
  have each (x : Fin n) : Eventually (fun i => ¬ (p i ∧ f i = x)) :=
    Often.notOften (fun ex => no ⟨x,ex⟩)
  obtain ⟨k,h⟩ := Eventually.fin _ each
  obtain ⟨i,hi,hit⟩ := hp k
  exact h i hi (f i) ⟨hit,rfl⟩

theorem nat {f : Nat → Nat} (bound : ∀ i, f i ≤ n) : Colors f :=
  (fin (fun i : Nat => (⟨f i,Nat.lt_succ_of_le (bound i)⟩ : Fin (n+1)))).ofEq
    fun _ _ eq => congrArg Fin.val eq

theorem twoCols {f : Nat → D → α} (each : ∀ d, Colors (fun i => f i d)) :
    Colors f := by
  apply ((each 0).pair (each 1)).ofEq
  intro i j e
  funext d
  rcases two d with rfl|rfl
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e
end Colors

variable {a : Input} (u : Run a)

def ExactAt (i : Nat) := u.values i = current (u.cut i)

def SameTry (k : Site) (P : Nat → Prop) (i : Nat) := u.site i = k ∧ P i

def Response (k : Site) (P Q : Nat → Prop) :=
  Often (SameTry u k P) → Often (fun i => SameTry u k P i ∧ Q i)

def AnyTime (_ : Nat) : Prop := True

def recvValue (d r) (i : Nat) :=
  let p := (u.state i).ports d r
  p.done < p.tail → p.done < u.values i (.nvlTail d r) 0

def sendValue (d s) (i : Nat) :=
  let w := (u.state i).wire d s
  let ready := (u.state i).ready d s
  w.sent + 2 ≤ ready ∨ ready = a.total d s →
    Enough ((u.state i).wire d s).sent ((u.state i).ready d s) (u.values i (.ready d s) 0)

/-- Recurrence conditions for actually observed instructions. One
joint vector suffices on repeated visits to the same local scanner PC
and registers. Scalar polls in the owner also use their local state.
No condition is imposed on unrelated sites in between. -/
structure Responsive : Prop where
  reserve : ∀ s t, Response u (.start s t) AnyTime (ExactAt u)
  send : ∀ d s, Response u (.submit d s) AnyTime (sendValue u d s)
  consume : ∀ d r, Response u (.receive d r) AnyTime (recvValue u d r)
  owner : ∀ d r f, Response u (.run d r) (fun i => u.owner d r i = f) (ExactAt u)
  scan : ∀ d b, Response u (.scan d) (fun i => (u.state i).scan d = b) (ExactAt u)

theorem responsive {u : Run a} (e : Sufficient u) : Responsive u := by
  obtain ⟨n,after⟩ := e
  have use (k p q) (cond : ∀ i, n ≤ i → u.site i = k → q i) : Response u k p q := by
    intro recurrent t
    obtain ⟨i,hi,hit⟩ := recurrent (max t n)
    exact ⟨i,by omega,hit,cond i (by omega) hit.1⟩
  refine ⟨fun _ _ => use _ _ _ ?_,fun _ _ => use _ _ _ ?_,fun _ _ => use _ _ _ ?_,
    fun _ _ _ => use _ _ _ ?_,fun _ _ => use _ _ _ ?_⟩
  all_goals
    intro i hi site
    have h := after i hi
    dsimp only at h
    rw [site] at h
    first
    | exact h
    | exact fun _ => h
    | intro lag
      dsimp only at h
      rw [h]
      exact lag

theorem repeatTry {u : Run a} {k} (schedule : u.Offered k) {i}
    (active : ∀ j, i ≤ j → (u.state j).waiting a k) :
    Often (SameTry u k AnyTime) := by
  intro n
  obtain ⟨j,_,late,site⟩ := Weak.later schedule active n
  exact ⟨j,late,site,trivial⟩

#assert_proof_axioms responsive
#assert_proof_axioms Colors.member
#assert_proof_axioms Colors.nat
#assert_proof_axioms repeatTry
end Q1.Progress.Extra
