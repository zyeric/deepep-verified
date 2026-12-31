import AHBase

/-! These occurrences use the original attempt index. A row with no hits still
inspects and advances. A routed row advances only on the full wait. -/
namespace Q1.Progress.CreditBridge
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open Extra.Fifo

open ForwardCredit (view View Change)
open N9.ForwarderBatch (Event)
variable {a : Input} (u : Run a) (d : D) (s : S) (r : R) {i j n q : Nat}

abbrev atRow (i : Nat) := row (u.state i) d s r

def Access (q i : Nat) (e : Event) :=
  u.event d r i = some e ∧ (atRow u d s r i).safe = q ∧ present (u.state i) d s q

def Inspect (q i : Nat) :=
  Access u d s r q i (.inspect s q (q % 4) ((a.cfg d r).mask s q))

def Copied (q i : Nat) :=
  ∃ slot, Access u d s r q i (.copyToNvl s q slot)

def Finished (q n : Nat) :=
  ∃ i j, i < j ∧ j < n ∧ Inspect u d s r q i ∧
    if (a.cfg d r).routed s q then
      (∃ k, i < k ∧ k < j ∧ Copied u d s r q k) ∧
        Access u d s r q j (.fullWait s q) ∧ u.site j = .waitCopy d r
    else Access u d s r q j (.skip s q)

theorem change (i : Nat) :
    atRow u d s r i = atRow u d s r (i+1) ∨
    ∃ e, u.event d r i = some e ∧ Change (a.cfg d r) s
      (atRow u d s r i) e (atRow u d s r (i+1)) := by
  cases h : u.event d r i with
  | none => exact .inl (congrArg (view s) (u.ignored h).symm)
  | some e => exact .inr ⟨e,rfl,ForwardCredit.project (a.formed d r)
      ((u.sound i).endp d r).reached (u.emitted h) s⟩

theorem grew (i : Nat) :
    (atRow u d s r i).safe ≤ (atRow u d s r (i+1)).safe := by
  rcases change u d s r i with same | ⟨e,_,step⟩
  · exact Nat.le_of_eq (congrArg View.safe same)
  generalize atRow u d s r i = v, atRow u d s r (i+1) = w at *
  cases step <;> simp

theorem useAt {e : Event} (edge : u.event d r i = some e)
    (atQ : (atRow u d s r i).safe = q)
    (done : q < (atRow u d s r (i+1)).inspected) : Access u d s r q i e := by
  have low := (rowBounds (u.sound i) d s r).1
  have high := (rowBounds (u.sound (i+1)) d s r).2.2
  have live := u.logged d r i
  have site := (live.mp (by rw [edge]; rfl)).1
  have pre : q < (u.state i).tails d s := by
    apply Nat.lt_of_not_ge
    intro bad
    have step : landed u d s i < landed u d s (i+1) :=
      Nat.lt_of_le_of_lt bad (Nat.lt_of_lt_of_le done high)
    rw [(effects u d s i).2.1 step |>.1] at site
    unfold ownerSite at site
    split at site <;> contradiction
  exact ⟨edge,atQ,resident (u.sound i)
    (Nat.le_trans ((u.sound i).wire d s).grants.bound (Nat.le_trans ((u.sound i).issued d r s)
      (Nat.le_trans low (Nat.le_of_eq atQ)))) pre⟩

private theorem metadataCross {v w : View} {e : Event} (h : Change (a.cfg d r) s v e w)
    (lo : v.inspected ≤ q) (hi : q < w.inspected) :
    v.safe = q ∧ e = .inspect s q (q%4) ((a.cfg d r).mask s q) := by
  cases h with
  | inspect ph =>
    simp [View.inspected,ph] at lo hi
    have eq : v.safe = q := by omega
    rw [eq]; exact ⟨rfl,rfl⟩
  | same => omega
  | skip ph _ | copy ph _ | wait ph | report ph _ _ | retire ph _ _ =>
    simp [View.inspected,ph] at lo hi <;> omega

theorem checked (zero : u.state 0 = World.initial a)
    (hi : q < (atRow u d s r n).inspected) : ∃ i, i < n ∧ Inspect u d s r q i := by
  have init : (atRow u d s r 0).inspected = 0 := by unfold atRow; rw [zero]; rfl
  obtain ⟨i,lt,lo,up⟩ := find (f := fun j => (atRow u d s r j).inspected) init hi
  rcases change u d s r i with same | ⟨e,ev,step⟩
  · dsimp only at lo up; rw [same] at lo; omega
  obtain ⟨atQ,rfl⟩ := metadataCross d s r step lo up
  exact ⟨i,lt,useAt u d s r ev atQ up⟩

private theorem data {v w : View} {e : Event} (h : Change (a.cfg d r) s v e w)
    (lo : v.copied ≤ q) (hi : q < w.copied) (hit : (a.cfg d r).routed s q = true) :
    v.safe = q ∧ q < v.inspected ∧ q < w.inspected ∧ ∃ slot, e = .copyToNvl s q slot := by
  cases h with
  | copy ph _ =>
    simp [View.copied,ph] at lo hi
    have eq : v.safe = q := by omega
    simp [View.inspected,ph,eq]
  | skip ph off =>
    simp [View.copied,ph] at lo hi
    have eq : v.safe = q := by omega
    rw [eq,hit] at off; contradiction
  | same => omega
  | inspect ph | wait ph | report ph _ _ | retire ph _ _ =>
    simp [View.copied,ph] at lo hi <;> omega

theorem captured (zero : u.state 0 = World.initial a)
    (hi : q < (atRow u d s r n).copied) (hit : (a.cfg d r).routed s q = true) :
    ∃ i k, i < k ∧ k < n ∧ Inspect u d s r q i ∧ Copied u d s r q k := by
  have init : (atRow u d s r 0).copied = 0 := by unfold atRow; rw [zero]; rfl
  obtain ⟨k,lt,lo,up⟩ := find (f := fun j => (atRow u d s r j).copied) init hi
  rcases change u d s r k with same | ⟨e,ev,step⟩
  · dsimp only at lo up; rw [same] at lo; omega
  obtain ⟨atQ,before,after,slot,rfl⟩ := data d s r step lo up hit
  obtain ⟨i,prior,seen⟩ := checked u d s r zero before
  exact ⟨i,k,prior,lt,seen,slot,useAt u d s r ev atQ after⟩

private theorem last {v w : View} {e : Event} (h : Change (a.cfg d r) s v e w)
    (lo : v.safe ≤ q) (hi : q < w.safe) :
    v.safe = q ∧ q < v.inspected ∧ q < w.inspected ∧
      ((e = .skip s q ∧ (a.cfg d r).routed s q = false) ∨
        (e = .fullWait s q ∧ q < v.copied)) := by
  cases h with
  | skip ph off =>
    have eq : v.safe = q := by simp only at hi; omega
    simp [View.inspected,ph,←eq,off]
  | wait ph =>
    have eq : v.safe = q := by simp only at hi; omega
    simp [View.inspected,View.copied,ph,←eq]
  | _ => exact False.elim (Nat.not_lt_of_ge lo hi)

theorem waitAt (h : u.event d r j = some (.fullWait s q)) :
    u.site j = .waitCopy d r := by
  have step := u.emitted h
  have site := ((u.logged d r j).mp (by rw [h]; rfl)).1
  generalize u.owner d r (j+1) = b at step
  generalize u.owner d r j = v at step site
  cases step with
  | waited phase => simp [site,ownerSite,Forward.waiting,phase]

theorem pendingHit (zero : u.state 0 = World.initial a) (i : Nat)
    (ph : (atRow u d s r i).phase = .pending) :
    (a.cfg d r).routed s (atRow u d s r i).safe = true := by
  induction i with
  | zero => unfold atRow at ph; rw [zero] at ph; contradiction
  | succ i ih =>
    rcases change u d s r i with same | ⟨e,_,step⟩
    · rw [←same] at ph ⊢; exact ih ph
    generalize atRow u d s r i = v, atRow u d s r (i+1) = w at *
    cases step with
    | copy _ on => exact on
    | same => exact ih ph
    | report off _ _ | retire off _ _ => exact ih ph
    | _ => contradiction

theorem finished (zero : u.state 0 = World.initial a)
    (hi : q < (atRow u d s r n).safe) : Finished u d s r q n := by
  have init : (atRow u d s r 0).safe = 0 := by unfold atRow; rw [zero]; rfl
  obtain ⟨j,lt,lo,up⟩ := find (f := fun j => (atRow u d s r j).safe) init hi
  rcases change u d s r j with same | ⟨e,ev,step⟩
  · dsimp only at lo up; rw [same] at lo; omega
  obtain ⟨atQ,before,after,tail⟩ := last d s r step lo up
  rcases tail with ⟨rfl,off⟩ | ⟨rfl,copy⟩
  · obtain ⟨i,prior,seen⟩ := checked u d s r zero before
    exact ⟨i,j,prior,lt,seen,by rw [ite_eq_right (by simp [off])]; exact useAt u d s r ev atQ after⟩
  · have hit : (a.cfg d r).routed s q = true := by
      have ph : (atRow u d s r j).phase = .pending := by
        unfold View.copied at copy
        split at copy
        · assumption
        · omega
      rw [←atQ]
      exact pendingHit u d s r zero j ph
    obtain ⟨i,k,prior,mid,seen,got⟩ := captured u d s r zero copy hit
    exact ⟨i,j,Nat.lt_trans prior mid,lt,seen,by
      rw [ite_eq_left hit]; exact ⟨⟨k,prior,mid,got⟩,useAt u d s r ev atQ after,waitAt u d s r ev⟩⟩

#assert_proof_axioms change
#assert_proof_axioms useAt
#assert_proof_axioms finished
end Q1.Progress.CreditBridge
