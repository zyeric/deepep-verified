import ProgressRun

namespace Q1.Progress
/-- Physical instruction groups for local progress. A sender may need a
different ticket of the same source to unlock a lane. An owner or receiver
may need its own pending copy. No group can call an unrelated endpoint. -/
def Work.uses (k : Work) (site : Site) : Bool :=
  match k with
  | .pack s =>
    match site with
    | .start t _ | .mark t _ _ => decide (t = s)
    | _ => false
  | .send d s => decide (site = .submit d s)
  | .deliver d s => decide (site = .deliver d s)
  | .issue d _ | .exit d => decide (site = .scan d)
  | .apply d s => decide (site = .apply d s)
  | .forward d r | .post d r | .retire d r =>
    decide (site = .run d r ∨ site = .waitCopy d r)
  | .consume d r => decide (site = .receive d r ∨ site = .finishRead d r)

namespace Run
variable {a : Input} {u : Run a}

def Offered (u : Run a) (k : Site) :=
  Weak (fun i => (u.state i).waiting a k) (fun i => u.site i = k)

def Schedules (u : Run a) (k : Work) := ∀ site, k.uses site = true → u.Offered site

theorem Fair.schedules (h : u.Fair) (k) : u.Schedules k :=
  fun site _ => h.offered site

theorem sender (s : S) (schedule : u.Schedules (.pack s))
    (exactReads : Eventually (fun i => u.values i = current (u.cut i))) :
    Tx.Attempts a s (fun i => (u.state i).heads s) (fun i => (u.state i).tx s) := by
  obtain ⟨b,fresh⟩ := exactReads
  constructor
  · intro t valid k active
    obtain ⟨j,hj,late,site⟩ := Weak.later (schedule (.start s t) (by simp [Work.uses]))
      (i := k) (fun l hl => ⟨valid,active l hl⟩) b
    refine ⟨j,hj,?_⟩
    dsimp only
    rw [u.next j,site,fresh j late]
    simp only [World.advance,Site.tx,ite_true]
    rfl
  · intro t d hit k active
    obtain ⟨j,hj,site⟩ := schedule (.mark s t d) (by simp [Work.uses]) k (fun l hl => ⟨hit,active l hl⟩)
    refine ⟨j,hj,?_⟩
    dsimp only
    rw [u.next j,site]
    simp only [World.advance,Site.tx,ite_true]

/-- Use weak scheduling only when no local execution has occurred. A
different actor (including a copy service offered at the wrong PC) can
stutter arbitrarily often. -/
theorem visit {α : Type} (proj : Nat → α) (want : α → Site)
    (keep : ∀ j, u.site j ≠ want (proj j) → proj (j+1) = proj j)
    (i : Nat) (offered : u.Offered (want (proj i)))
    (active : ∀ j, i ≤ j → proj j = proj i → (u.state j).waiting a (want (proj i))) :
    ∃ j, i ≤ j ∧ u.site j = want (proj j) ∧ proj j = proj i := by
  apply firstVisit proj (fun j => u.site j = want (proj j)) keep
  apply Classical.byContradiction
  intro never
  have fixed (j) (hj : i ≤ j) : proj j = proj i := by
    induction hj with
    | refl => rfl
    | @step k hk ih => exact (keep k (fun fire => never ⟨k,hk,fire⟩)).trans ih
  obtain ⟨j,hj,visit⟩ := offered i (fun j hj => active j hj (fixed j hj))
  exact never ⟨j,hj,by rw [fixed j hj,visit]⟩

/-- Fixed *effective* controls and eventually fresh actual reads, obtained
from different premises. No equality between successive worlds is needed. -/
structure Suffix (u : Run a) (n : Nat) : Prop where
  same : ∀ i, n ≤ i → u.cut i = u.cut n
  reads : ∀ i, n ≤ i → u.values i = current (u.cut i)

namespace Suffix
variable {n : Nat} (h : u.Suffix n)
include h

theorem eq {i j} (hi : n ≤ i) (hj : n ≤ j) : u.cut i = u.cut j :=
  (h.same i hi).trans (h.same j hj).symm

theorem ports (d) {i j} (hi : n ≤ i) (hj : n ≤ j) :
    (u.state i).ports d = (u.state j).ports d :=
  congrArg (fun q => q.port d) (h.eq hi hj)

theorem tails (d) {i j} (hi : n ≤ i) (hj : n ≤ j) :
    (u.state i).tails d = (u.state j).tails d :=
  funext fun s => congrArg (fun q => (q.link d s).published) (h.eq hi hj)

theorem noPack (s) (schedule : u.Schedules (.pack s)) : ¬ Ready a (u.cut n) (.pack s) := by
  rintro ⟨waiting,room⟩
  have late : Eventually fun i => ∀ d,
      (((u.state i).tx s).lane d).board.ready < a.total d s →
      (((u.state i).tx s).lane d).board.ready < (u.state i).heads s d + 4 := by
    refine ⟨n,fun i hi => ?_⟩
    change ∀ d, ((u.cut i).link d s).ready < a.total d s →
      ((u.cut i).link d s).ready < ((u.cut i).link d s).applied + 4
    rw [h.same i hi]
    exact room
  obtain ⟨k,done⟩ := Tx.finish (fun i => (u.sound i).tx s) (fun i => (u.sound i).credit s)
    (fun i => (u.move i).jobs s) (sender s schedule ⟨n,h.reads⟩) late
  have endAt : (u.cut (max k n)).joined s = true := done _ (Nat.le_max_left _ _)
  rw [h.same _ (Nat.le_max_right _ _),waiting] at endAt
  contradiction

theorem noSend (d s) (schedule : u.Schedules (.send d s)) : ¬ Ready a (u.cut n) (.send d s) := by
  intro enabled
  have active (i) (hi : n ≤ i) : (u.state i).waiting a (.submit d s) := by
    change ((u.cut i).link d s).sent < a.total d s
    rw [h.same i hi]
    exact Nat.lt_of_lt_of_le enabled.1 ((u.valid n).links d s).readyBound
  obtain ⟨i,hi,fire⟩ := schedule _ (by simp [Work.uses]) n active
  have gap : Ready a (u.cut i) (.send d s) := by rw [h.same i hi]; exact enabled
  have diff : ((u.state i).wire d s).sent < ((u.state (i+1)).wire d s).sent := by
    rw [u.next i,fire,h.reads i hi]
    simp only [World.advance,Wire.sent_credit,Site.wire,and_self,ite_true]
    exact Wire.sendGrows gap
  exact (Nat.ne_of_lt diff) (congrArg (fun q => (q.link d s).sent) (h.eq hi (by omega : n ≤ i+1)))

theorem noDelivery (d s) (schedule : u.Schedules (.deliver d s)) : ¬ Ready a (u.cut n) (.deliver d s) := by
  intro enabled
  have active (i) (hi : n ≤ i) : (u.state i).waiting a (.deliver d s) := by
    change Ready a (u.cut i) (.deliver d s)
    rw [h.same i hi]; exact enabled
  obtain ⟨i,hi,fire⟩ := schedule _ (by simp [Work.uses]) n active
  have diff : (u.state i).tails d s < (u.state (i+1)).tails d s := by
    rw [u.next i,fire]
    simp only [World.advance,World.tails,Wire.pub_credit,Site.wire,and_self,ite_true]
    exact ((u.sound i).wire d s).delivery (active i hi)
  exact Nat.ne_of_lt diff (congrFun (h.tails d hi (by omega : n ≤ i+1)) s)

theorem noApply (d s) (schedule : u.Schedules (.apply d s)) : ¬ Ready a (u.cut n) (.apply d s) := by
  intro enabled
  have active (i) (hi : n ≤ i) : (u.state i).waiting a (.apply d s) := by
    change Ready a (u.cut i) (.apply d s)
    rw [h.same i hi]; exact enabled
  obtain ⟨i,hi,fire⟩ := schedule _ (by simp [Work.uses]) n active
  have diff : (u.state i).heads s d < (u.state (i+1)).heads s d := by
    rw [u.next i,fire]
    simp only [World.advance,World.heads,Wire.applied_credit,Site.wire,and_self,ite_true]
    exact ((u.sound i).wire d s).application (active i hi)
  exact (Nat.ne_of_lt diff) (congrArg (fun q => (q.link d s).applied) (h.eq hi (by omega : n ≤ i+1)))

def scans (u : Run a) (n : Nat) (d : D) (x : Scanner) :=
  ∃ i, n ≤ i ∧ (u.state i).scan d = x

theorem scanOrbit (d) (offered : u.Offered (.scan d)) (live : (u.cut n).exited d = false) :
    Scanner.Orbit ((u.cut n).port d) (scans u n d) := by
  have running (i) (hi : n ≤ i) : (u.state i).waiting a (.scan d) := by
    change (u.cut i).exited d = false
    rw [h.same i hi]; exact live
  refine ⟨⟨_,n,Nat.le_refl _,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact running i hi
  · rintro _ ⟨i,hi,rfl⟩
    have stay (j) (off : u.site j ≠ .scan d) :
        (u.state (j+1)).scan d = (u.state j).scan d := by
      rw [u.next j]
      simp [World.advance,off]
    obtain ⟨j,hj,fire,eq⟩ := firstVisit (fun j => (u.state j).scan d)
      (fun j => u.site j = .scan d) stay (i := i)
      (offered i (fun j later => running j (by omega)))
    have after : n ≤ j := by omega
    refine ⟨j+1,by omega,?_⟩
    rw [u.next j,fire,h.reads j after]
    simp only [World.advance,ite_true,scanCurrent,eq]
    change ((u.state i).scan d).tick ((u.cut j).port d) _ = _
    rw [h.same j after]

theorem noIssue (d s) (schedule : u.Schedules (.issue d s)) : ¬ Ready a (u.cut n) (.issue d s) := by
  rintro ⟨pending,enough,caught⟩
  obtain ⟨openScan,live⟩ := waitingLive (u.valid n) pending
  apply (h.scanOrbit d (schedule _ (by simp [Work.uses])) openScan).issue s _ _ _ live caught enough
  rintro _ ⟨i,hi,rfl⟩
  exact congrArg (fun q => (q.link d s).issued) (h.same i hi)

theorem noExit (d) (schedule : u.Schedules (.exit d)) : ¬ Ready a (u.cut n) (.exit d) :=
  fun enabled => (h.scanOrbit d (schedule _ (by simp [Work.uses])) enabled.1).exit enabled.2

#assert_proof_axioms noPack
#assert_proof_axioms noSend
#assert_proof_axioms noDelivery
#assert_proof_axioms noApply
#assert_proof_axioms noIssue
#assert_proof_axioms noExit
end Suffix
end Run
end Q1.Progress
