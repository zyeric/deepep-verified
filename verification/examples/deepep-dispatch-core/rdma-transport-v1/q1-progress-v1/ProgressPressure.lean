import ProgressNegative

namespace Q1.Progress

/-- The scanner changes private state even when the minimum is still
zero. Thus a stable cut need not give a stationary machine. -/
theorem Scanner.turns (x : Scanner) (running : x.exited = false) (p o) :
    x.tick p o ≠ x := by
  intro same
  have cursor := congrArg Scanner.cursor same
  simp only [tick,running,Bool.false_eq_true,ite_false] at same cursor
  split at same
  · cases flags : x.flags with
    | none =>
      have eq := congrArg Scanner.flags same
      simp [flags,observe] at eq
    | some f =>
      have eq := congrArg Scanner.cursor same
      simp [flags,visit] at eq
  · rename_i done
    unfold finish at same
    split at same
    · have eq := congrArg Scanner.exited same
      simp [running] at eq
    · have eq : 0 = x.cursor := congrArg Scanner.cursor same
      omega

namespace Drop.Missing
variable {a : Input} {u : Run a} {ban : Site}

theorem except (h : Missing u ban) :
    ∃ n, (∀ i, n ≤ i → u.cut i = u.cut n) ∧
      ∀ k, k.uses ban = false → ¬ Ready a (u.cut n) k := by
  obtain ⟨n,stable⟩ := u.settles
  refine ⟨n,fun i hi => stable i n hi (Nat.le_refl _),?_⟩
  intro k off ready
  have sched : u.Schedules k := by
    intro site use t active
    have ne : site ≠ ban := by rintro rfl; exact Bool.false_ne_true (off.symm.trans use)
    exact h.others site (listed (active t (Nat.le_refl _))) ne t
  obtain ⟨j,hj,diff⟩ := Run.localChange k n sched h.latest ready
  exact diff (stable n j (Nat.le_refl _) hj)

theorem moves (h : Missing u ban) (d) (allowed : Site.scan d ≠ ban)
    (openScan : ∀ i, ((u.state i).scan d).exited = false) :
    Fixed u.cut ∧ ¬ Fixed u.state := by
  refine ⟨u.settles,?_⟩
  rintro ⟨t,same⟩
  have waiting : (u.state t).waiting a (.scan d) := openScan t
  obtain ⟨j,late,site⟩ := h.others (.scan d) (listed waiting) allowed t
  apply Scanner.turns ((u.state j).scan d) (openScan j)
    ((u.state j).ports d) (scanRead (u.values j) d)
  have eq := congrArg (fun y => y.scan d) (same (j+1) j (by omega) late)
  rw [u.next j,site] at eq
  simpa only [World.advance,ite_true] using eq

end Drop.Missing

namespace Cases.Pressure
open Drop

/-- Five tickets, no other traffic. Seven readers have no output here.
Even those seven must inspect every record and release their inputs. -/
def a : Input := ⟨fun _ => 0,fun s => if s = 0 then 5 else 0,
  fun _ d _ => if d = 0 then 1 else 0,0⟩

theorem counts : a.total 0 0 = 5 ∧ a.total 1 0 = 0 ∧ a.total 0 1 = 0 ∧
    a.rows 0 0 = 5 ∧ a.rows 0 7 = 0 := by decide +kernel

variable {x : World} {ban : Site}

def Off (x : World) (ban : Site) := ∀ k, k.uses ban = false → ¬ Ready a (x.cut a) k

theorem filled (v : x.Sound a) (off : Off x ban)
    (pack : (Work.pack 0).uses ban = false)
    (send : (Work.send 0 0).uses ban = false)
    (deliver : (Work.deliver 0 0).uses ban = false)
    (no : (x.scan 0).issued 0 = 0) :
    x.ready 0 0 = 4 ∧ (x.wire 0 0).sent = 4 ∧ x.tails 0 0 = 4 := by
  have chain := v.project
  have credit : x.heads 0 0 ≤ (x.scan 0).issued 0 := (v.wire 0 0).grants.bound
  have bound : x.ready 0 0 ≤ x.heads 0 0 + 4 := (v.tx 0).reserved 0
  have ready : x.ready 0 0 = 4 := by
    apply Classical.byContradiction
    intro short
    apply off _ pack
    constructor
    · cases e : (x.cut a).joined 0
      · rfl
      · have eq : x.ready 0 0 = 5 := (chain.packed _ e _).trans counts.1
        omega
    · intro d pending
      rcases two d with rfl | rfl
      · change x.ready 0 0 < x.heads 0 0 + 4; omega
      · rw [counts.2.1] at pending
        exact (Nat.not_lt_zero _ pending).elim
  have sent : (x.wire 0 0).sent = 4 := by
    have upper : (x.wire 0 0).sent ≤ x.ready 0 0 := (v.wire 0 0).bound
    have aligned := (v.wire 0 0).aligned (by rw [counts.1]; omega)
    have noSend : ¬ (x.wire 0 0).sent + 2 ≤ x.ready 0 0 :=
      fun can => off _ send ⟨show (x.wire 0 0).sent < x.ready 0 0 by omega,.inl can⟩
    omega
  exact ⟨ready,sent,(Nat.le_antisymm (v.wire 0 0).data.bound
    (Nat.le_of_not_gt (off _ deliver))).trans sent⟩

theorem reports (v : x.Sound a) (off : Off x ban) (r)
    (consume : (Work.consume 0 r).uses ban = false)
    (forward : (Work.forward 0 r).uses ban = false) (s) :
    (x.ports 0 r).report s = x.tails 0 s := by
  have room := ((v.project.owners 0 r).drain (off _ consume)).2.1
  exact Nat.le_antisymm ((v.endp 0 r).bound s)
    (Nat.le_of_not_gt fun gap => off _ forward ⟨room,s,gap⟩)

def slow : Run a := run .initial (.run 0 7)

theorem afterSkipWait : Missing slow (.run 0 7) := noRun .initial _ _ ⟨rfl,rfl⟩

theorem starved (i) :
    ((slow.state i).endp 0 7).owner = ((World.initial a).endp 0 7).owner := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [slow.next]
    exact (holdRun 0 7 (afterSkipWait.pending i) _ _ (afterSkipWait.absent i)).1.trans ih

theorem slowReader :
    a.rows 0 7 = 0 ∧ Fixed slow.cut ∧ ¬ Fixed slow.state ∧ neverDone slow ∧
      Eventually (fun i =>
        (slow.state i).tails 0 0 = 4 ∧ ((slow.state i).scan 0).issued 0 = 0 ∧
        ((slow.state i).ports 0 7).report 0 = 0 ∧
        ∀ r, r ≠ 7 → ((slow.state i).ports 0 r).report 0 = 4) := by
  have h := afterSkipWait
  have still (i) : ((slow.state i).ports 0 7).report 0 = 0 := by
    simp only [World.ports,Endpoint.port,starved]; rfl
  have active (i) : ((slow.state i).scan 0).exited = false := by
    cases flag : ((slow.state i).scan 0).exited
    · rfl
    · have stopped := ((slow.sound i).scan 0).stopped flag 7
      exact (Bool.false_ne_true ((h.pending i).1.symm.trans stopped)).elim
  obtain ⟨flat,moving⟩ := h.moves 0 (by decide) active
  obtain ⟨n,const,off⟩ := h.except
  refine ⟨counts.2.2.2.2,flat,moving,h.stalls,n,fun i hi => ?_⟩
  have paused : Off (slow.state i) (.run 0 7) := by
    intro k unused
    change ¬ Ready a (slow.cut i) k
    rw [const i hi]
    exact off k unused
  have low := (slow.sound i).issued 0 7 0
  rw [still i] at low
  have zero := Nat.eq_zero_of_le_zero low
  obtain ⟨_,_,pub⟩ := filled (slow.sound i) paused rfl rfl rfl zero
  refine ⟨pub,zero,still i,fun r diff => ?_⟩
  exact (reports (slow.sound i) paused r rfl (by simp [Work.uses,Ne.symm diff]) 0).trans pub

#assert_proof_axioms slowReader
end Cases.Pressure
end Q1.Progress
