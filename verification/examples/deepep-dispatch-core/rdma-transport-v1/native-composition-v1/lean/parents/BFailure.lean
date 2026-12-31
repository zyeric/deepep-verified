import BPairStall
import BTerminal

/-! Missing responses in the presence of the other services.
Two global executions with exactly one named failed response each. -/
namespace Q1.Progress.Native.Joint
open Extra (VoteAt Plateau)
open Extra.Window (Base Column Blocked ColumnMiss FlagMiss denied)
variable {a : Input} {B : Launch} {v : Pair.Trace B} {c : D}

def Diagnosis (u : Run a) : Prop :=
  ∃ n, Plateau u n ∧ (
    (∃ d s r, Blocked a (u.cut n) d s ∧ ColumnMiss u d r s) ∨
    ((∀ s, (u.cut n).joined s = true) ∧
      ∃ d r, Ready a (u.cut n) (.exit d) ∧ FlagMiss u d r))

theorem diagnosis (cold : v.state 0 = Pair.initial B) (base : ∀ e, Base (v.channel e)) :
    (∀ i, ¬ End v i) ↔ ∃ e, Diagnosis (v.channel e) := by
  constructor
  · intro never
    apply Classical.byContradiction
    intro none
    have fair : v.Fair := by
      intro e
      apply (fairIff _).mpr
      apply Classical.byContradiction
      intro no
      exact none ⟨e,(Extra.Window.characterize (base e)).mp (fun i done => no ⟨i,done⟩)⟩
    obtain ⟨k,ok⟩ := (contract v cold fair).finish
    exact never k (ok k (Nat.le_refl _))
  · rintro ⟨e,diag⟩ i finished
    exact (Extra.Window.characterize (base e)).mpr diag i (finished.done.complete e)

theorem reportOnly (large : 4 < (B.slice c).total 0 0) :
    ∃ v : Pair.Trace B, Isolated B c (Extra.Reports.trace (B.slice c)) v ∧
      (∀ e d r, VoteAt (v.channel e) d r) ∧
      (∀ e d r s, ColumnMiss (v.channel e) d r s ↔ e = c ∧ d = 0 ∧ r = 1 ∧ s = 0) ∧
      ∃ n, Plateau (v.channel c) n ∧ Blocked (B.slice c) ((v.channel c).cut n) 0 0 := by
  obtain ⟨bad,flags,fault⟩ := Extra.Window.counterIssue large
  let v := interleave (withPeer B c (Extra.Reports.trace (B.slice c)))
  have h := isolate (B := B) (c := c) bad
  have all (e d r) : VoteAt (v.channel e) d r := by
    by_cases eq : e = c
    · subst e; exact (h.same.vote d r).mpr (flags d r)
    · exact (Extra.Window.ofOriginal (h.peer e eq).1).vote d r
  have miss (e d r s) : ColumnMiss (v.channel e) d r s ↔
      e = c ∧ d = 0 ∧ r = 1 ∧ s = 0 := by
    by_cases eq : e = c
    · subst e; exact (h.same.missingColumn d r s).trans ((fault d r s).trans
        (iff_of_eq (by simp)))
    · exact iff_of_false (fun no => denied.mpr no
        ((Extra.Window.ofOriginal (h.peer e eq).1).column d r s)) (fun h => eq h.1)
  refine ⟨v,h,all,miss,?_⟩
  obtain ⟨n,flat,reason⟩ := (Extra.Window.characterize (h.base c)).mp h.never
  rcases reason with ⟨d,s,r,block,no⟩|⟨_,d,r,_,no⟩
  · obtain ⟨_,rfl,_,rfl⟩ := (miss c d r s).mp no
    exact ⟨n,flat,block⟩
  · exact (denied.mpr no (all c d r)).elim

theorem flagOnly (B : Launch) (c : D) :
    ∃ v : Pair.Trace B, Isolated B c (Extra.Rows.trace (B.slice c)) v ∧
      (∀ e d r s, Column (v.channel e) d r s) ∧
      (∀ e d r, FlagMiss (v.channel e) d r ↔ e = c ∧ d = 0 ∧ r = 1) ∧
      ∃ n, Plateau (v.channel c) n ∧ (∀ s, ((v.channel c).cut n).joined s = true) ∧
        Ready (B.slice c) ((v.channel c).cut n) (.exit 0) := by
  obtain ⟨bad,reports,fault⟩ := Extra.Window.counterExit (B.slice c)
  let v := interleave (withPeer B c (Extra.Rows.trace (B.slice c)))
  have h := isolate (B := B) (c := c) bad
  have all (e d r s) : Column (v.channel e) d r s := by
    by_cases eq : e = c
    · subst e; exact (h.same.column d r s).mpr (reports d r s)
    · exact (Extra.Window.ofOriginal (h.peer e eq).1).column d r s
  have miss (e d r) : FlagMiss (v.channel e) d r ↔ e = c ∧ d = 0 ∧ r = 1 := by
    by_cases eq : e = c
    · subst e; exact (h.same.missingFlag d r).trans ((fault d r).trans (iff_of_eq (by simp)))
    · exact iff_of_false (fun no => denied.mpr no
        ((Extra.Window.ofOriginal (h.peer e eq).1).vote d r)) (fun h => eq h.1)
  refine ⟨v,h,all,miss,?_⟩
  obtain ⟨n,flat,reason⟩ := (Extra.Window.characterize (h.base c)).mp h.never
  rcases reason with ⟨d,s,r,_,no⟩|⟨joined,d,r,ready,no⟩
  · exact (denied.mpr no (all c d r s)).elim
  · obtain ⟨_,rfl,_⟩ := (miss c d r).mp no
    exact ⟨n,flat,joined,ready⟩

#assert_proof_axioms diagnosis
#assert_proof_axioms reportOnly
#assert_proof_axioms flagOnly
end Q1.Progress.Native.Joint
