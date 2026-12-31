import ODClockSource
import ODRawRevisit

/-! Sufficient input timing. Owner proposals can be earlier than those
of other lanes. Nonowners need not read the same retirement value. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
open N9.CoordinatorWindow.Projected (activeLane)
open Q1.Progress.Evening (AtRead)
open Viability (blank Aligned)
set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

structure Timely (a : Program) : Prop where
  recent : ∀ c d i l, i - 1 ≤ a.clock c d i l
  owner : ∀ c d i s l, a.clock c d i (activeLane s) ≤ a.clock c d i l

variable {B : Launch} {v : Pair.Trace B} {a : Program} {i n : Nat}
    {c d : D} {r : R} {l : L} {b : Scanner}

theorem probe_of_row (atRow : row b = some r) :
    b.exited = false ∧ b.flags = none ∧ b.cursor = r.val := by
  have live : b.exited = false := by
    apply Bool.eq_false_iff.mpr
    intro stop
    simp [row,stop] at atRow
  have bound : b.cursor < 8 := by
    apply Nat.lt_of_not_ge
    intro full
    simp [row,Nat.not_lt_of_ge full] at atRow
  have off : b.flags = none := by
    cases flag : b.flags with
    | none => rfl
    | some _ => simp [row,live,bound,flag] at atRow
  have eq : (⟨b.cursor,bound⟩ : R) = r := by simpa [row,live,bound,off] using atRow
  exact ⟨live,off,congrArg Fin.val eq⟩

theorem asks (site : (v.channel c).site i = .scan d)
    (atRow : row ((v.state i c).scan d) = some r) (l : L) :
    AtRead (v.channel c) i (.retired d r) l := by
  change row (((v.channel c).state i).scan d) = some r at atRow
  obtain ⟨live,off,cursor⟩ := probe_of_row atRow
  have bound : (((v.channel c).state i).scan d).cursor < 8 := by rw [cursor]; exact r.isLt
  have eq : (⟨_,bound⟩ : R) = r := Fin.ext cursor
  simp [AtRead,site,World.asks,live,bound,off,eq]

theorem onlyFlag (follow : Follows v a n) (lt : i < n) {x : Nat}
    (hit : ((v.channel c).offer i).sample l = some x) :
    ∃ d r, (v.channel c).site i = .scan d ∧ row ((v.state i c).scan d) = some r ∧ x = 0 := by
  have good : Online.basic ((v.channel c).offer i) := by
    change Online.basic ((v.offer i).atChannel c)
    rw [follow i lt]
    exact Online.basicProject (k := issue a i (v.state i) (RetireTime.ledger v i))
      (Online.proposalBasic (fun _ => a.route i)
        (fun _ => stale (a.route i) (fun c d => a.clock c d i)
          (v.state i) (RetireTime.ledger v i) i) i) c
  rcases good l with absent | ⟨zero,d,scan⟩
  · rw [absent] at hit
    contradiction
  have eq : x = 0 := Option.some.inj (hit.symm.trans zero)
  change (v.channel c).site i = .scan d at scan
  cases atRow : row ((v.state i c).scan d) with
  | some r => exact ⟨d,r,scan,atRow,eq⟩
  | none =>
    obtain ⟨home,site⟩ := routeOfScan follow lt scan
    change ((v.offer i).atChannel c).sample l = some 0 at zero
    rw [follow i lt] at zero
    simp [Choice.atChannel,issue,Online.propose,home,site,stale,older,atRow] at zero

theorem earlier (h : Timely a) (v : Pair.Trace B) (i : Nat) (c d : D) (r : R)
    (s : S) (gap : blank ((v.state i c).scan d) (activeLane s) = true) (l : L) :
    timeAt v a i c d r (activeLane s) ≤ timeAt v a i c d r l := by
  unfold timeAt cut
  split
  · exact ProbeClock.earlier _ _ _ _ gap _
  exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
    Nat.le_trans (Nat.min_le_right _ _) (h.owner c d i s l)⟩

theorem cover (h : Timely a) (follow : Follows v a n) (lt : i < n)
    (site : (v.channel c).site i = .scan d) (atRow : row ((v.state i c).scan d) = some r)
    (s : S) (empty : ((v.state i c).scan d).sample (activeLane s) = none)
    (skip : ((v.channel c).offer i).sample (activeLane s) ≠ some 0) (l : L) :
    ((v.channel c).offer i).sample l ≠ some 0 := by
  intro hit
  have gap : blank ((v.state i c).scan d) (activeLane s) = true := by
    simp [blank,empty,(probe_of_row atRow).2.1]
  rw [sampleAt follow lt site atRow l] at hit
  apply skip
  rw [sampleAt follow lt site atRow (activeLane s)]
  split at hit
  · next staleLane =>
    rw [ite_eq_left ⟨staleLane.1,Nat.lt_of_le_of_lt (earlier h v i c d r s gap l) staleLane.2⟩]
  contradiction

private theorem firstRecent (i : Nat) (q : L → Nat) (bound : ∀ l, i-1 ≤ q l)
    (ls : List L) : i-1 ≤ ProbeClock.first i q ls := by
  induction ls with
  | nil => exact Nat.sub_le _ _
  | cons l ls ih =>
    rw [ProbeClock.first]
    exact Nat.le_min.mpr ⟨bound l,ih⟩

theorem recent (h : Timely a) (v : Pair.Trace B) (i : Nat) (c d : D) (r : R)
    (ok : Aligned ((v.state i c).scan d)) (l : L) : i-1 ≤ timeAt v a i c d r l := by
  have stay : i-1 ≤ min i (a.clock c d i l) :=
    Nat.le_min.mpr ⟨Nat.sub_le _ _,h.recent c d i l⟩
  unfold timeAt cut
  split
  · unfold ProbeClock.select
    split
    · next choose =>
      obtain ⟨gap,s,rfl⟩ := choose
      have no : ¬ ∃ k, blank ((v.state i c).scan d) k ≠ true := by
        rintro ⟨k,prior⟩
        exact prior (ok s gap k)
      rw [ite_eq_right no]
      exact firstRecent i _ (h.recent c d i) _
    exact stay
  exact stay

theorem revisit (init : v.state 0 = Pair.initial B) (h : Timely a)
    (follow : ∀ n, Follows v a n)
    (ok : ∀ c d i, Aligned ((v.state i c).scan d)) : Poll.RawRevisit v := by
  intro c w l i t lt _ ask x paid
  have steps := follow (t+1)
  obtain ⟨d,r,site,atRow,rfl⟩ := onlyFlag (c := c) steps (Nat.lt_succ_self _) paid
  have same := asks (v := v) (c := c) site atRow l
  have key : w = .retired d r := Option.some.inj (ask.symm.trans same)
  subst w
  have low : i ≤ t-1 := by omega
  have flag := seenBefore init steps (Nat.lt_succ_self _) site atRow paid
    (Nat.le_trans low (recent h v t c d r (ok c d t) l))
  change ((v.state i c).ports d r).retired.toNat ≤ 0
  rw [flag]
  exact Nat.le_refl _

#assert_proof_axioms probe_of_row
#assert_proof_axioms asks
#assert_proof_axioms onlyFlag
#assert_proof_axioms earlier
#assert_proof_axioms cover
#assert_proof_axioms recent
#assert_proof_axioms revisit
#print axioms cover
#print axioms revisit
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.ClockMachine
