import BReader

/-! Lift A's local row projection to named positions on the original clock.
Only the active projection is consumed. This does not posit an F2 history. -/
namespace Q1.Progress.Native
open ForwardCredit (view View Change)
open N9.ForwarderBatch (Event)
variable {a : Input} (u : Run a) (d : D) (r : R) (s : S)

def point (i : Nat) := view s (u.owner d r i)

def Inspects (i q : Nat) : Prop :=
  (point u d r s i).safe = q ∧ (point u d r s i).phase = .idle ∧
  u.event d r i = some (.inspect s q (q%4) ((a.cfg d r).mask s q))

def Copies (j q : Nat) : Prop :=
  (point u d r s j).safe = q ∧ (point u d r s j).phase = .routed ∧
  ∃ slot, u.event d r j = some (.copyToNvl s q slot)

def Waits (k q : Nat) : Prop :=
  (point u d r s k).safe = q ∧ (point u d r s k).phase = .pending ∧
  u.event d r k = some (.fullWait s q)

def Skips (k q : Nat) : Prop :=
  (point u d r s k).safe = q ∧ (point u d r s k).phase = .routed ∧
  u.event d r k = some (.skip s q)

def Route (i k q : Nat) :=
  ((a.cfg d r).routed s q = false ∧ i < k ∧ Skips u d r s k q) ∨
  ((a.cfg d r).routed s q = true ∧ ∃ j, i < j ∧ j < k ∧ Copies u d r s j q ∧ Waits u d r s k q)

def Covered (n q : Nat) :=
  ∃ i k, k < n ∧ Inspects u d r s i q ∧ Route u d r s i k q

structure Cursor (n : Nat) (v : View) : Prop where
  finished : ∀ q, q < v.safe → Covered u d r s n q
  routed : v.phase = .routed → ∃ i, i < n ∧ Inspects u d r s i v.safe
  pending : v.phase = .pending →
    (a.cfg d r).routed s v.safe = true ∧
      ∃ i j, i < j ∧ j < n ∧ Inspects u d r s i v.safe ∧ Copies u d r s j v.safe

variable {u d r s} {i j k q n m : Nat} {v w : View} {e : Event}

theorem Route.before (h : Route u d r s i k q) : i < k := by
  rcases h with ⟨_,lt,_⟩ | ⟨_,j,ij,jk,_⟩ <;> omega

theorem Covered.later (h : Covered u d r s n q) (le : n ≤ m) : Covered u d r s m q := by
  obtain ⟨i,k,lt,inspect,route⟩ := h
  exact ⟨i,k,Nat.lt_of_lt_of_le lt le,inspect,route⟩

theorem Cursor.more (h : Cursor u d r s n v) : Cursor u d r s (n+1) v := by
  refine ⟨fun _ lt => (h.finished _ lt).later (Nat.le_succ _),?_,?_⟩
  · intro phase
    obtain ⟨i,lt,inspect⟩ := h.routed phase
    exact ⟨i,by omega,inspect⟩
  · intro phase
    obtain ⟨on,i,j,ij,jn,inspect,copy⟩ := h.pending phase
    exact ⟨on,i,j,ij,by omega,inspect,copy⟩

theorem Cursor.idles (h : Cursor u d r s n v) (eq : w.safe = v.safe) (ph : w.phase = .idle) :
    Cursor u d r s (n+1) w :=
  ⟨fun _ lt => h.more.finished _ (eq ▸ lt),by simp [ph],by simp [ph]⟩

theorem Cursor.add (h : Cursor u d r s n v) (new : Covered u d r s (n+1) v.safe) :
    Cursor u d r s (n+1) {v with safe := v.safe+1,phase := .idle} := by
  refine ⟨?_,by simp,by simp⟩
  intro t lt
  change t < v.safe + 1 at lt
  by_cases same : t = v.safe
  · exact same.symm ▸ new
  · exact h.more.finished t (by omega)

theorem Cursor.change (h : Cursor u d r s n v) (atN : point u d r s n = v)
    (recorded : u.event d r n = some e) (delta : Change (a.cfg d r) s v e w) :
    Cursor u d r s (n+1) w := by
  cases delta with
  | same => exact h.more
  | inspect phase =>
    refine ⟨h.more.finished,fun _ => ⟨n,Nat.lt_succ_self _,?_,?_,recorded⟩,by simp⟩
    · rw [atN]
    · rw [atN]; exact phase
  | skip phase off =>
    obtain ⟨i,lt,seen⟩ := h.routed phase
    apply h.add
    exact ⟨i,n,Nat.lt_succ_self _,seen,.inl ⟨off,lt,by rw [atN],by rw [atN]; exact phase,recorded⟩⟩
  | @copy slot phase on =>
    obtain ⟨i,lt,seen⟩ := h.routed phase
    exact ⟨h.more.finished,by simp,fun _ =>
      ⟨on,i,n,lt,Nat.lt_succ_self _,seen,by rw [atN],by rw [atN]; exact phase,slot,recorded⟩⟩
  | wait phase =>
    obtain ⟨on,i,j,ij,jn,seen,copy⟩ := h.pending phase
    apply h.add
    exact ⟨i,n,Nat.lt_succ_self _,seen,.inr
      ⟨on,j,ij,jn,copy,by rw [atN],by rw [atN]; exact phase,recorded⟩⟩
  | report phase _ _ => exact h.idles rfl phase
  | retire phase _ _ => exact h.idles rfl phase

theorem cursor (u : Run a) (cold : u.state 0 = World.initial a) (d r s n) :
    Cursor u d r s n (point u d r s n) := by
  induction n with
  | zero =>
    have start : point u d r s 0 = ⟨0,0,.idle,false⟩ := by
      rw [point,Run.owner,cold]; rfl
    rw [start]
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,by simp,by simp⟩
  | succ n ih =>
    cases log : u.event d r n with
    | none =>
      have eq : point u d r s (n+1) = point u d r s n := congrArg (view s) (u.ignored log)
      rw [eq]
      exact ih.more
    | some event =>
      have actual : emit a (u.state n) (u.offer n) d r = some event := log
      exact ih.change rfl log (transition (u.reached n) (u.step n) actual s)

#assert_proof_axioms Route.before
#assert_proof_axioms Covered.later
#assert_proof_axioms Cursor.more
#assert_proof_axioms Cursor.idles
#assert_proof_axioms Cursor.add
#assert_proof_axioms Cursor.change
#assert_proof_axioms cursor
end Q1.Progress.Native
