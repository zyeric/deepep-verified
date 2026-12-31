import WindowContract
import FiniteDelay

namespace Q1.Progress.Extra.Window
open Checkpoint

variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {n : Nat}

/-- A cofinally repeated *actual* request eventually gets no adequate
answer on any matching attempt. There is no failed-action premise. -/
def Denied (u : Run a) (d : D) (p : Scanner → Prop) (reply : Nat → Prop) :=
  let calls := SameTry u (.scan d) (atBoard u d p)
  Often calls ∧ Eventually (fun i => calls i → ¬ reply i)

theorem denied {p reply} :
    ¬ Response u (.scan d) (atBoard u d p) reply ↔ Denied u d p reply := by
  constructor
  · intro failed
    have actual : Often (SameTry u (.scan d) (atBoard u d p)) :=
      Classical.byContradiction fun no => failed (fun h => (no h).elim)
    obtain ⟨k,miss⟩ := Often.notOften (P := fun i =>
      SameTry u (.scan d) (atBoard u d p) i ∧ reply i) (fun someReply => failed (fun _ => someReply))
    exact ⟨actual,k,fun i late call answer => miss i late ⟨call,answer⟩⟩
  · rintro ⟨visits,k,off⟩ grant
    obtain ⟨i,hi,call,answer⟩ := grant visits k
    exact off i hi call answer

def FlagMiss (u : Run a) (d : D) (r : R) := Denied u d (Vote r) (rowResult u d r)
def ColumnMiss (u : Run a) (d : D) (r : R) (s : S) :=
  Denied u d (Request a d r s) (observed u d r s)

theorem noGrant (base : Base u) (flat : Plateau u n) (jam : Blocked a (u.cut n) d s) :
    ∃ r, ColumnMiss u d r s := by
  apply Classical.byContradiction
  intro never
  apply flat.blockIssue (base.schedules (.issue d s)) _ jam.active
  intro r
  apply needed flat jam.gap
  exact Classical.byContradiction fun absent => never ⟨r,denied.mp absent⟩

theorem noVote (base : Base u) (flat : Plateau u n) (off : Ready a (u.cut n) (.exit d)) :
    ∃ r, FlagMiss u d r := by
  apply Classical.byContradiction
  intro never
  apply flat.blockExit (base.schedules (.exit d)) _ off
  intro r
  exact Classical.byContradiction fun absent => never ⟨r,denied.mp absent⟩

theorem eachSource (base : Base u) (flat : Plateau u n) (off : (u.cut n).joined s = false) :
    ∃ d r, Blocked a (u.cut n) d s ∧ ColumnMiss u d r s := by
  obtain ⟨e,jam⟩ := exhaust (u.valid n) (base.silent flat) s off
  obtain ⟨reader,missing⟩ := noGrant base flat jam
  exact ⟨e,reader,jam,missing⟩

/-- Every stalled run falls in one of these classes under just
scheduling, ordinary reads, transport and copies. In the second case
every source has joined. In the first class other exit issues may coexist. -/
theorem characterize (base : Base u) :
    Cases.neverDone u ↔ ∃ n, Plateau u n ∧ (
      (∃ d s r, Blocked a (u.cut n) d s ∧ ColumnMiss u d r s) ∨
      ((∀ s, (u.cut n).joined s = true) ∧
        ∃ d r, Ready a (u.cut n) (.exit d) ∧ FlagMiss u d r)) := by
  constructor
  · intro never
    obtain ⟨k,stable⟩ := u.settles
    have flat : Plateau u k := ⟨fun i hi => stable i k hi (Nat.le_refl _)⟩
    refine ⟨k,flat,?_⟩
    rcases failure (u.valid k) (base.silent flat) (never k) with
      ⟨src,dst,jam⟩ | ⟨joined,dst,exit⟩
    · obtain ⟨reader,miss⟩ := noGrant base flat jam
      exact .inl ⟨dst,src,reader,jam,miss⟩
    · obtain ⟨reader,miss⟩ := noVote base flat exit
      exact .inr ⟨joined,dst,reader,exit,miss⟩
  · rintro ⟨k,flat,issue⟩ i done
    have atK : Complete a (u.cut k) := by
      have same : u.cut (max i k) = u.cut i :=
        congrArg (fun x : World => x.cut a) (u.stays done _ (Nat.le_max_left _ _))
      rw [← flat.same (max i k) (Nat.le_max_right _ _),same]
      exact done
    rcases issue with ⟨_,src,_,jam,_⟩ | ⟨_,dst,_,off,_⟩
    · exact Bool.false_ne_true (jam.unjoined.symm.trans (atK.joined src))
    · exact Bool.false_ne_true (off.1.symm.trans (atK.exited dst))

theorem restrict (response : ReportAt u d r s) : Column u d r s := by
  obtain ⟨k,stable⟩ := u.settles
  intro hits t
  obtain ⟨j,hj,_,_,large⟩ := hits k
  have atJ : ((u.cut j).link d s).issued+4 < a.total d s := large
  have broad := hits.weaken (Q := SameTry u (.scan d) (atBoard u d (Report r s)))
    fun _ e => ⟨e.1,e.2.1⟩
  obtain ⟨i,late,⟨site,pre⟩,ok⟩ := response broad (max k t)
  refine ⟨i,by omega,⟨site,pre,?_⟩,ok⟩
  change ((u.cut i).link d s).issued+4 < a.total d s
  rw [stable i j (by omega) hj]
  exact atJ

theorem counterExit (a : Input) :
    let v := Rows.trace a
    Shared v ∧ (∀ d r s, Column v d r s) ∧
      (∀ d r, FlagMiss v d r ↔ d = 0 ∧ r = 1) := by
  obtain ⟨base,all,fault⟩ := Rows.sole a
  refine ⟨base,fun d r s => restrict (all d r s),fun d r => ?_⟩
  change Denied _ _ _ _ ↔ _
  rw [← denied]
  change ¬ VoteAt _ _ _ ↔ _
  rw [fault]; exact Classical.not_not

theorem counterIssue (large : 4 < a.total 0 0) :
    let v := Reports.trace a
    Shared v ∧ (∀ d r, VoteAt v d r) ∧
      (∀ d r s, ColumnMiss v d r s ↔ d = 0 ∧ r = 1 ∧ s = 0) := by
  obtain ⟨base,all,fault⟩ := Reports.sole large
  refine ⟨base,all,fun d r s => ?_⟩
  change Denied _ _ _ _ ↔ _
  rw [← denied]
  change ¬ Column _ _ _ _ ↔ _
  constructor
  · intro no
    exact Classical.byContradiction fun other => no (restrict ((fault d r s).mpr other))
  · rintro ⟨rfl,rfl,rfl⟩ supply
    obtain ⟨k,stable⟩ := (Reports.trace a).settles
    have flat : Plateau (Reports.trace a) k := ⟨fun i hi => stable i k hi (Nat.le_refl _)⟩
    have gap : (((Reports.trace a).cut k).link 0 0).issued+4 < a.total 0 0 := by
      change (Reports.board a k).issued 0 + 4 < a.total 0 0
      rw [Reports.unpaid large]; exact large
    exact Reports.failure large (needed flat gap supply)

#assert_proof_axioms eachSource
#assert_proof_axioms characterize
#assert_proof_axioms counterExit
#assert_proof_axioms counterIssue
end Q1.Progress.Extra.Window
