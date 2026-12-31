import OneBitFailure

/-! A separate live-reader obstruction. Only lane zero can get a stale
report. All retirement flag vectors are exact. This works for every input
with more than one window on the monitored link. -/
namespace Q1.Progress.Extra.Reports
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers (Credit)

def pos (k) := Rows.pos k + 1
theorem small (k) : pos k ≤ 3 := Nat.succ_le_succ (Rows.small k)

def attempt (a : Input) (i : Nat) : Attempt :=
  if i%18 = 17 then fresh (Drop.order a (.scan 0) (i/18))
  else ⟨.scan 0,fun l => if i%18 = pos (i/18) ∧ l = 0 then some 0 else none⟩
def trace (a : Input) : Run a := driveRun .initial (attempt a)
def board (a : Input) (i) := ((trace a).state i).scan 0

theorem inside (a : Input) (k j : Nat) (hj : j < 17) :
    (trace a).offer (18*k+j) =
      ⟨.scan 0,fun l => if j = pos k ∧ l = 0 then some 0 else none⟩ := by
  change attempt a _ = _
  simp [attempt,show (18*k+j) % 18 = j by omega,show (18*k+j) / 18 = k by omega,
    show j ≠ 17 by omega]

theorem outside (a : Input) (k : Nat) :
    (trace a).offer (18*k+17) = fresh (Drop.order a (.scan 0) k) := by
  change attempt a _ = _
  simp [attempt,show (18*k+17) % 18 = 17 by omega,show (18*k+17) / 18 = k by omega]

theorem schedule (a : Input) (w) : (trace a).FairKind w := by
  intro site _ t on
  by_cases yes : site = .scan 0
  · exact ⟨18*t+0,by omega,(congrArg Attempt.site (inside a t 0 (by decide))).trans yes.symm⟩
  obtain ⟨j,hj,hit⟩ := repeats .idle (listed (on t (Nat.le_refl _))) t
  refine ⟨18*j+17,by omega,?_⟩
  simp [Run.site,outside,Drop.order,hit,yes,fresh]

structure Track (k j : Nat) (b : Scanner) : Prop where
  unpaid : b.issued 0 = 0
  live : b.exited = false
  cursor : b.cursor = j/2
  flags : (j%2 = 0 ∧ b.flags = none) ∨ (j%2 = 1 ∧ b.flags = some (fun _ => false))
  fresh : j ≤ 1 → b.sample 0 = none
  low : pos k + 1 ≤ j → b.sample 0 = some 0

variable {a : Input} {k j i : Nat} {b : Scanner}

theorem Track.demand (h : Track k j b) (odd : j%2 = 1) (e : j/2 < 8)
    (x : World) (same : x.scan 0 = b) (l : L) :
    x.asks a l (.scan 0) = some (.report 0 ⟨j/2,e⟩ (laneSource l)) := by
  have ready : b.flags = some (fun _ => false) :=
    (h.flags.resolve_left fun left => by omega).2
  simp [World.asks,same,h.live,h.cursor,e,ready]

theorem within (zero : (board a i).issued 0 = 0) :
    let q := (trace a).cut i
    (q.link 0 0).applied = 0 ∧ (q.link 0 0).ready ≤ 4 ∧ (q.link 0 0).published ≤ 4 := by
  have v := (trace a).valid i
  have bound := (v.links 0 0).reserved
  have chain := v.chain 0 0 0
  change (((trace a).cut i).link 0 0).issued = 0 at zero
  dsimp only
  omega

variable (large : 4 < a.total 0 0)
include large

theorem Track.step (h : Track k j (board a (18*k+j))) (hj : j < 16) :
    Track k (j+1) (board a (18*k+j+1)) := by
  let x := board a (18*k+j)
  let p := ((trace a).state (18*k+j)).ports 0
  let o := scanRead ((trace a).values (18*k+j)) 0
  have live : x.exited = false := h.live
  have atRow : x.cursor = j/2 := h.cursor
  have under : x.cursor < 8 := by omega
  let r : R := ⟨x.cursor,under⟩
  have active : (p r).retired = false :=
    (waitingLive ((trace a).valid (18*k+j))
      (Nat.lt_of_le_of_lt (within h.unpaid).2.2 large)).2 r
  have fired : (trace a).site (18*k+j) = .scan 0 :=
    congrArg Attempt.site (inside a k j (by omega))
  change Track _ _ (((trace a).state _).scan 0)
  rw [scanStep _ _ fired]
  change Track k (j+1) (x.tick p o)
  rcases h.flags with ⟨even,clear⟩ | ⟨odd,saved⟩
  · change x.flags = none at clear
    have eq : x.tick p o = x.observe p o r := by simp [Scanner.tick,live,under,clear,r]
    rw [eq]
    refine ⟨h.unpaid,live,by simp only [Scanner.observe]; omega,
      .inr ⟨by omega,by simp [Scanner.observe,active]⟩,fun bound => h.fresh (by omega),?_⟩
    intro late
    apply h.low
    unfold pos Rows.pos at *
    omega
  · change x.flags = some (fun _ => false) at saved
    have eq : x.tick p o = x.visit p o r (fun _ => false) := by
      simp [Scanner.tick,live,under,saved,r]
    rw [eq]
    refine ⟨h.unpaid,live,by simp only [Scanner.visit]; omega,
      .inl ⟨by omega,rfl⟩,by intro; omega,?_⟩
    intro late
    by_cases now : j = pos k
    · have demand := h.demand (a := a) odd (by omega) _ rfl 0
      have instr : (trace a).offer (18*k+j) =
          ⟨.scan 0,fun l => if l = 0 then some 0 else none⟩ := by
        rw [inside a k j (by omega)]
        simp [now]
      have fault : o.head 0 r = 0 := by
        simp [o,r,scanRead,Run.values,instr,World.values,demand,atRow]
      cases v : x.sample 0 <;> simp [Scanner.visit,fault,v,Credit.merge]
    · have prev : x.sample 0 = some 0 := h.low (by omega)
      simp [Scanner.visit,prev,Credit.merge]

omit large in
theorem Track.wrap (h : Track k 16 (board a (18*k+16))) :
    Track (k+1) 0 (board a (18*k+17)) := by
  have kept := h.low (by have := small k; omega)
  have paid : (board a (18*k+16)).paid 0 = 0 := by
    have val : (board a (18*k+16)).sample (activeLane 0) = some 0 := kept
    simp [Scanner.paid,val,Credit.commitHead,h.unpaid]
  have no : (board a (18*k+16)).empty ≠ true := by
    intro e
    rw [(Scanner.empty_iff _).mp e 0] at kept
    contradiction
  have cur : (board a (18*k+16)).cursor = 8 := h.cursor
  have site : (trace a).site (18*k+16) = .scan 0 :=
    congrArg Attempt.site (inside a k 16 (by decide))
  rw [show 18*k+17 = 18*k+16+1 by omega,board,scanStep _ _ site]
  change Track _ _ ((board a _).tick _ _)
  simp only [Scanner.tick,h.live,Bool.false_eq_true,ite_false,cur,Nat.lt_irrefl,
    Scanner.finish,no]
  exact ⟨paid,rfl,rfl,.inl ⟨rfl,rfl⟩,fun _ => rfl,by intro; omega⟩

theorem pass (start : Track k 0 (board a (18*k))) (j) (hj : j ≤ 16) :
    Track k j (board a (18*k+j)) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [← Nat.add_assoc]
    exact (ih (by omega)).step large (by omega)

theorem start (k) : Track k 0 (board a (18*k)) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,.inl ⟨rfl,rfl⟩,fun _ => rfl,by intro; omega⟩
  | succ k ih =>
    have off : (trace a).site (18*k+17) ≠ .scan 0 := by
      simp only [Run.site,outside,fresh,Drop.order]; split <;> simp_all
    rw [show 18*(k+1) = 18*k+17+1 by omega,board,scanFrame 0 _ off]
    exact (pass large ih 16 (by decide)).wrap

theorem unpaid (i) : (board a i).issued 0 = 0 := by
  let p := i / 18
  let j := i % 18
  have time : i = 18*p+j := by unfold p j; omega
  rw [time]
  by_cases last : j = 17
  · rw [last]; exact (pass large (start large p) 16 (by decide)).wrap.unpaid
  · exact (pass large (start large p) j (by unfold j at *; omega)).unpaid

#assert_proof_axioms unpaid
#assert_proof_axioms schedule
#assert_proof_axioms within
end Q1.Progress.Extra.Reports
