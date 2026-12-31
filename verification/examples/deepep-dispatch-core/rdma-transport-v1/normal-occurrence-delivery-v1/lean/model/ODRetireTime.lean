import NWPosting

/-! One immutable retirement timestamp per (channel, destination, row).
Zero denotes that no positive version has been published. The ledger for
tick i is formed from states through i, before the attempt at i. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.RetireTime
open Q1.Progress.Evening (monotone)
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

abbrev Tags := D → D → R → Nat
def empty : Tags := fun _ _ _ => 0
def bump (k i : Nat) (bit : Bool) := if k = 0 ∧ bit = true then i+1 else k
def mark (old : Tags) (i : Nat) (y : Pair.State) : Tags := fun c d r =>
  bump (old c d r) i (((y c).ports d r).retired)

variable {B : Launch} {v : Pair.Trace B} {i j t : Nat} {c d : D} {r : R}

def ledger (v : Pair.Trace B) : Nat → Tags
  | 0 => empty
  | i+1 => mark (ledger v i) i (v.state (i+1))

private theorem next {P : Nat → Prop} {k : Nat} {bit : Bool}
    (lo : k ≤ i) (past : ∀ t, t ≤ i → (P t ↔ 0 < k ∧ k ≤ t))
    (forward : P i → P (i+1)) (updated : P (i+1) ↔ bit = true) :
    bump k i bit ≤ i+1 ∧
      ∀ t, t ≤ i+1 → (P t ↔ 0 < bump k i bit ∧ bump k i bit ≤ t) := by
  have keep : 0 < k → bit = true :=
    fun pos => updated.mp (forward ((past i (Nat.le_refl _)).mpr ⟨pos,lo⟩))
  constructor
  · unfold bump
    split <;> omega
  intro t le
  rcases Nat.lt_or_eq_of_le le with before | rfl
  · rw [past t (Nat.le_of_lt_succ before)]
    unfold bump
    split <;> omega
  rw [updated]
  unfold bump
  split
  · next h => exact ⟨fun _ => ⟨Nat.succ_pos _,Nat.le_refl _⟩,fun _ => h.2⟩
  next no =>
    exact ⟨fun yes => ⟨Nat.pos_of_ne_zero (fun eq => no ⟨eq,yes⟩),Nat.le_succ_of_le lo⟩,
      fun h => keep h.1⟩

theorem records (cold : v.state 0 = Pair.initial B) (i : Nat) (c d : D) (r : R) :
    ledger v i c d r ≤ i ∧ ∀ t, t ≤ i →
      (((v.state t c).ports d r).retired = true ↔
        0 < ledger v i c d r ∧ ledger v i c d r ≤ t) := by
  induction i with
  | zero =>
    refine ⟨Nat.le_refl _,?_⟩
    intro t bound
    have eq := Nat.eq_zero_of_le_zero bound
    rw [eq,cold]
    change (false = true ↔ 0 < 0 ∧ 0 ≤ 0)
    decide
  | succ i ih =>
    have forward (now : ((v.state i c).ports d r).retired = true) :
        ((v.state (i+1) c).ports d r).retired = true := by
      have le := monotone (v.channel c) (.retired d r) (Nat.le_succ i)
      change ((v.state i c).ports d r).retired.toNat ≤
        ((v.state (i+1) c).ports d r).retired.toNat at le
      rw [now] at le
      cases later : ((v.state (i+1) c).ports d r).retired <;> simp [later] at le ⊢
    rw [ledger]
    exact next (P := fun t => ((v.state t c).ports d r).retired = true)
      (bit := ((v.state (i+1) c).ports d r).retired) ih.1 ih.2 forward Iff.rfl

theorem positive (cold : v.state 0 = Pair.initial B) :
    ((v.state i c).ports d r).retired = true ↔ 0 < ledger v i c d r := by
  obtain ⟨bound,all⟩ := records cold i c d r
  rw [all i (Nat.le_refl _)]
  exact ⟨And.left,fun h => ⟨h,bound⟩⟩

theorem published (cold : v.state 0 = Pair.initial B) (pos : 0 < ledger v i c d r) :
    Poll.Written v (.put c (.retired d r) (ledger v i c d r)) := by
  obtain ⟨bound,all⟩ := records cold i c d r
  have now := (all _ bound).mpr ⟨pos,Nat.le_refl _⟩
  refine ⟨Nat.le_refl _,?_⟩
  intro t lt
  have before : ((v.state t c).ports d r).retired = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    exact Nat.not_le_of_lt lt ((all t (Nat.le_trans (Nat.le_of_lt lt) bound)).mp hit).2
  change ((v.state t c).ports d r).retired.toNat <
    ((v.state (ledger v i c d r) c).ports d r).retired.toNat
  rw [before,now]
  decide

theorem unique (cold : v.state 0 = Pair.initial B) (pos : 0 < j) (byNow : j ≤ i)
    (wr : Poll.Written v (.put c (.retired d r) j)) : ledger v i c d r = j := by
  obtain ⟨bound,all⟩ := records cold i c d r
  have hit : ((v.state j c).ports d r).retired = true := by
    have lt := wr.2 0 pos
    change ((v.state 0 c).ports d r).retired.toNat < ((v.state j c).ports d r).retired.toNat at lt
    cases flag : ((v.state j c).ports d r).retired <;> simp [flag] at lt ⊢
  obtain ⟨positiveTime,le⟩ := (all j byNow).mp hit
  apply Nat.le_antisymm le
  apply Nat.le_of_not_gt
  intro earlier
  have bad := wr.2 _ earlier
  change ((v.state (ledger v i c d r) c).ports d r).retired.toNat <
    ((v.state j c).ports d r).retired.toNat at bad
  rw [(all _ bound).mpr ⟨positiveTime,Nat.le_refl _⟩,hit] at bad
  exact Nat.lt_irrefl _ bad

#assert_proof_axioms records
#assert_proof_axioms positive
#assert_proof_axioms published
#assert_proof_axioms unique
#print axioms records
#print axioms unique
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.RetireTime
