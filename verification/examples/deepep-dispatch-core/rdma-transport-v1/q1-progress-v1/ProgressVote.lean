import ProgressPressure

/-! A weak visibility countermodel. In each pass one of lanes 30 and 31
gets a (possibly old) false at the first retirement flag. The two lanes
alternate. No progress or completed first pass is supplied. -/
namespace Q1.Progress.Cases.Vote

def lane (k : Nat) : L := if k % 2 = 0 then 30 else 31

def offer (a : Input) (i : Nat) : Attempt :=
  if i % 18 = 17 then fresh (Drop.order a (.scan 0) (i / 18))
  else ⟨.scan 0,fun l => if i % 18 = 0 ∧ l = lane (i / 18) then some 0 else none⟩

def run (a : Input) : Run a := driveRun .initial (offer a)

theorem inside (a : Input) (k j : Nat) (hj : j < 17) :
    offer a (18*k+j) = ⟨.scan 0,fun l => if j = 0 ∧ l = lane k then some 0 else none⟩ := by
  simp [offer,show (18*k+j) % 18 = j by omega, show (18*k+j) / 18 = k by omega,
    show j ≠ 17 by omega]

theorem outside (a : Input) (k : Nat) :
    offer a (18*k+17) = fresh (Drop.order a (.scan 0) k) := by
  simp [offer,show (18*k+17) % 18 = 17 by omega,show (18*k+17) / 18 = k by omega]

theorem schedule (a : Input) (which) : (run a).FairKind which := by
  intro site _ t on
  by_cases yes : site = .scan 0
  · refine ⟨18*t,by omega,?_⟩
    change (offer a (18*t+0)).site = site
    rw [inside a t 0 (by decide),yes]
  obtain ⟨j,hj,hit⟩ := repeats .idle (listed (on t (Nat.le_refl _))) t
  refine ⟨18*j+17,by omega,?_⟩
  change (offer a _).site = site
  simp [outside,Drop.order,hit,yes,fresh]

structure Phase (l : L) (i : Nat) (b : Scanner) : Prop where
  live : b.exited = false
  row : b.cursor = i / 2
  flags : (i % 2 = 0 ∧ b.flags = none) ∨
    ∃ f, i % 2 = 1 ∧ b.flags = some f ∧ (i = 1 → f l = false)
  seen : 2 ≤ i → b.sample l ≠ none

variable {b : Scanner} {l : L} {j : Nat}

theorem Phase.step (h : Phase l j b) (hj : j < 16) (p o)
    (zero : j = 0 → o.flag l 0 = false) :
    Phase l (j+1) (b.tick p o) := by
  have row := h.row
  have within : b.cursor < 8 := by omega
  let r : R := ⟨b.cursor,within⟩
  rcases h.flags with ⟨even,none⟩ | ⟨f,odd,held,first⟩
  · have eq : b.tick p o = b.observe p o r := by simp [Scanner.tick,h.live,within,none,r]
    rw [eq]
    refine ⟨h.live,by simp only [Scanner.observe]; omega,.inr ⟨_,by omega,rfl,?_⟩,?_⟩
    · intro one
      have start : j = 0 := by omega
      have atZero : r = 0 := Fin.ext (by change b.cursor = 0; omega)
      simp [atZero,zero start]
    · intro late
      exact h.seen (by omega)
  · have eq : b.tick p o = b.visit p o r f := by simp [Scanner.tick,h.live,within,held,r]
    rw [eq]
    refine ⟨h.live,by simp only [Scanner.visit]; omega,.inl ⟨by omega,rfl⟩,?_⟩
    intro late
    simp only [Scanner.visit]
    split
    · rename_i seen
      exact h.seen (by
        by_cases single : j = 1
        · exact (Bool.false_ne_true ((first single).symm.trans seen)).elim
        · omega)
    · simp

theorem Phase.wrap (h : Phase l 16 b) (p o) (next : L) : Phase next 0 (b.tick p o) := by
  have nonempty : ¬ b.empty = true :=
    fun empty => h.seen (by decide) ((Scanner.empty_iff b).mp empty l)
  have cursor : b.cursor = 8 := h.row
  simp only [Scanner.tick,h.live,Bool.false_eq_true,ite_false,cursor,Nat.lt_irrefl,
    Scanner.finish,nonempty]
  exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩,by intro; omega⟩

def board (a : Input) (i) := ((run a).state i).scan 0

theorem Phase.initial (h : Phase l 0 b) : b.flags = none := by
  rcases h.flags with ⟨_,z⟩ | ⟨_,bad,_⟩
  · exact z
  · contradiction

theorem Phase.asks (h : Phase l 0 b) (x : World) (a : Input) (l' : L) (eq : x.scan 0 = b) :
    x.asks a l' (.scan 0) = some (.retired 0 0) := by
  have row : b.cursor = 0 := h.row
  simp [World.asks,eq,row,h.live,h.initial]

variable (a : Input) (k : Nat)

theorem tick (j : Nat) (hj : j < 17) :
    board a (18*k+j+1) = (board a (18*k+j)).tick (((run a).state (18*k+j)).ports 0)
      (scanRead ((run a).values (18*k+j)) 0) := by
  have site : (run a).site (18*k+j) = .scan 0 := congrArg Attempt.site (inside a k j hj)
  rw [board,(run a).next,site]
  simp only [World.advance,ite_true,board]

theorem pass (start : Phase (lane k) 0 (board a (18*k))) (j : Nat) (hj : j ≤ 16) :
    Phase (lane k) j (board a (18*k+j)) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [← Nat.add_assoc,tick a k j (by omega)]
    apply (ih (by omega)).step (by omega)
    rintro rfl
    have asked := start.asks ((run a).state (18*k)) a (lane k) rfl
    have request : (run a).offer (18*k) = ⟨.scan 0,
        fun l => if l = lane k then some 0 else none⟩ := by
      change offer a (18*k) = _
      simpa using inside a k 0 (by decide)
    simp [scanRead,Run.values,request,World.values,asked]

theorem finish (start : Phase (lane k) 0 (board a (18*k))) :
    Phase (lane (k+1)) 0 (board a (18*k+17)) := by
  rw [show 18*k+17 = 18*k+16+1 by omega,tick a k 16 (by decide)]
  exact (pass a k start 16 (by decide)).wrap _ _ _

theorem start : Phase (lane k) 0 (board a (18*k)) := by
  induction k with
  | zero => exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩,by intro; omega⟩
  | succ k ih =>
    have off : (run a).site (18*k+17) ≠ .scan 0 := by
      change (offer a _).site ≠ _
      rw [outside]
      simp only [fresh,Drop.order]
      split <;> simp_all
    have eq : board a (18*(k+1)) = board a (18*k+17) := by
      rw [show 18*(k+1) = 18*k+17+1 by omega,board,(run a).next]
      simp only [World.advance,off,ite_false,board]
    rw [eq]
    exact finish a k ih

theorem alive (i) : (board a i).exited = false := by
  let j := i % 18
  let p := i / 18
  have time : i = 18*p+j := by unfold p j; omega
  rw [time]
  by_cases last : j = 17
  · rw [last]
    exact (finish a p (start a p)).live
  · exact (pass a p (start a p) j (by unfold j at *; omega)).live

#assert_proof_axioms alive
#assert_proof_axioms schedule
#assert_proof_axioms Phase.step
#assert_proof_axioms Phase.wrap
end Q1.Progress.Cases.Vote
