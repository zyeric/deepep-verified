import FrequentProof

/-! A different defect from alternating lanes. Here the *same* lane 30
is always the laggard. Its first stale flag alternates between two rows,
so even a whole fresh warp reread of each row can fail to finish. -/
namespace Q1.Progress.Extra.Rows
open Cases

def pos (k : Nat) := 2*(k%2)
def row (k : Nat) : R := ⟨k%2,by omega⟩

def attempt (a : Input) (i : Nat) : Attempt :=
  if i%18 = 17 then fresh (Drop.order a (.scan 0) (i/18))
  else ⟨.scan 0,fun l => if i%18 = pos (i/18) ∧ l = 30 then some 0 else none⟩

def trace (a : Input) : Run a := driveRun .initial (attempt a)
def board (a : Input) (i : Nat) := ((trace a).state i).scan 0

theorem inside (a : Input) (k j : Nat) (hj : j < 17) :
    (trace a).offer (18*k+j) =
      ⟨.scan 0,fun l => if j = pos k ∧ l = 30 then some 0 else none⟩ := by
  change attempt a _ = _
  simp [attempt,show (18*k+j) % 18 = j by omega,show (18*k+j) / 18 = k by omega,
    show j ≠ 17 by omega]

theorem outside (a : Input) (k : Nat) :
    (trace a).offer (18*k+17) = fresh (Drop.order a (.scan 0) k) := by
  change attempt a _ = _
  simp [attempt,show (18*k+17) % 18 = 17 by omega,show (18*k+17) / 18 = k by omega]

theorem schedule (a : Input) (which) : (trace a).FairKind which := by
  intro site _ t on
  by_cases yes : site = .scan 0
  · exact ⟨18*t+0,by omega,(congrArg Attempt.site (inside a t 0 (by decide))).trans yes.symm⟩
  obtain ⟨j,hj,hit⟩ := repeats .idle (listed (on t (Nat.le_refl _))) t
  refine ⟨18*j+17,by omega,?_⟩
  simp [Run.site,outside,Drop.order,hit,yes,fresh]

theorem small (k) : pos k ≤ 2 := by unfold pos; omega

structure Track (k j : Nat) (b : Scanner) : Prop where
  live : b.exited = false
  cursor : b.cursor = j/2
  flags : (j%2 = 0 ∧ b.flags = none) ∨
    ∃ f, j%2 = 1 ∧ b.flags = some f ∧ (j = pos k + 1 → f 30 = false)
  held : pos k + 2 ≤ j → b.sample 30 ≠ none

variable {a : Input} {k j : Nat} {b : Scanner}

theorem Track.demand (h : Track k j b) (even : j%2 = 0)
    (e : j/2 < 8) (x : World) (same : x.scan 0 = b) (l : L) :
    x.asks a l (.scan 0) = some (.retired 0 ⟨j/2,e⟩) := by
  have clear : b.flags = none := by
    rcases h.flags with ⟨_,z⟩ | ⟨_,bad,_⟩
    · exact z
    · omega
  simp [World.asks,same,h.live,h.cursor,e,clear]

theorem Track.step (h : Track k j (board a (18*k+j))) (hj : j < 16) :
    Track k (j+1) (board a (18*k+j+1)) := by
  let x := board a (18*k+j)
  let p := ((trace a).state (18*k+j)).ports 0
  let o := scanRead ((trace a).values (18*k+j)) 0
  have forced (same : j = pos k) (lt : x.cursor < 8) :
      o.flag 30 ⟨x.cursor,lt⟩ = false := by
    have ev : j%2 = 0 := by unfold pos at same; omega
    have asks := h.demand (a := a) ev (by omega) _ rfl 30
    have cursor : x.cursor = j/2 := h.cursor
    have instr : (trace a).offer (18*k+j) =
        ⟨.scan 0,fun l => if l = 30 then some 0 else none⟩ := by
      rw [inside a k j (by omega)]
      simp [same]
    simp [o,scanRead,Run.values,instr,World.values,asks,cursor]
  have fired : (trace a).site (18*k+j) = .scan 0 :=
    congrArg Attempt.site (inside a k j (by omega))
  change Track _ _ (((trace a).state _).scan 0)
  rw [scanStep _ _ fired]
  change Track k (j+1) (x.tick p o)
  have live : x.exited = false := h.live
  have atRow : x.cursor = j/2 := h.cursor
  have within : x.cursor < 8 := by omega
  rcases h.flags with ⟨even,clear⟩ | ⟨f,odd,held,prior⟩
  · change x.flags = none at clear
    have eq : x.tick p o = x.observe p o ⟨x.cursor,within⟩ := by
      simp [Scanner.tick,live,within,clear]
    rw [eq]
    refine ⟨live,by simp only [Scanner.observe]; omega,.inr ⟨_,by omega,rfl,?_⟩,?_⟩
    · intro now
      simp [forced (by omega) within]
    · intro late
      apply h.held
      unfold pos at *
      omega
  · change x.flags = some f at held
    have eq : x.tick p o = x.visit p o ⟨x.cursor,within⟩ f := by
      simp [Scanner.tick,live,within,held]
    rw [eq]
    refine ⟨live,by simp only [Scanner.visit]; omega,.inl ⟨by omega,rfl⟩,?_⟩
    intro late
    simp only [Scanner.visit]
    split
    · rename_i skipped
      apply h.held
      by_cases immediately : j = pos k+1
      · exact (Bool.false_ne_true ((prior immediately).symm.trans skipped)).elim
      · omega
    · simp

theorem Track.wrap (h : Track k 16 (board a (18*k+16))) :
    Track (k+1) 0 (board a (18*k+17)) := by
  have old : Vote.Phase 30 16 (board a (18*k+16)) := by
    refine ⟨h.live,h.cursor,?_,fun _ => h.held (by have := small k; omega)⟩
    rcases h.flags with ⟨ev,no⟩ | ⟨f,odd,_⟩
    · exact .inl ⟨ev,no⟩
    · contradiction
  have act : (trace a).site (18*k+16) = .scan 0 :=
    congrArg Attempt.site (inside a k 16 (by decide))
  rw [show 18*k+17 = 18*k+16+1 by omega,board,scanStep _ _ act]
  have initial := old.wrap (((trace a).state (18*k+16)).ports 0)
    (scanRead ((trace a).values (18*k+16)) 0) 30
  exact ⟨initial.live,initial.row,.inl ⟨rfl,initial.initial⟩,by intro; omega⟩

theorem pass (start : Track k 0 (board a (18*k))) (j) (hj : j ≤ 16) :
    Track k j (board a (18*k+j)) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).step (by omega)

theorem start (a : Input) (k : Nat) : Track k 0 (board a (18*k)) := by
  induction k with
  | zero => exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩,by intro; omega⟩
  | succ k ih =>
    have off : (trace a).site (18*k+17) ≠ .scan 0 := by
      simp only [Run.site,outside,fresh,Drop.order]
      split <;> simp_all
    rw [show 18*(k+1) = 18*k+17+1 by omega,board,scanFrame 0 _ off]
    exact (pass ih 16 (by decide)).wrap

theorem alive (a : Input) (i) : (board a i).exited = false := by
  let p := i / 18
  let j := i % 18
  have time : i = 18*p+j := by unfold p j; omega
  rw [time]
  by_cases last : j = 17
  · rw [last]; exact (pass (start a p) 16 (by decide)).wrap.live
  · exact (pass (start a p) j (by unfold j at *; omega)).live

#assert_proof_axioms alive
#assert_proof_axioms schedule
end Q1.Progress.Extra.Rows
