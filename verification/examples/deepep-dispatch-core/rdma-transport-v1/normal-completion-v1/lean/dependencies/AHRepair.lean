import AHPulse

/-! A local criterion for a fair exact continuation, conditional on the
actual future offers. Any already chosen F2 prefix extends without
rewriting an earlier frame. Future offers here are just a finite
sequence of native scans/idles followed by current values. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)


namespace Recovery
variable {b : Scanner} {p : Ports} {o : ScanRead}

def Off (u : Run a) (d : D) (i : Nat) :=
  u.site i = .idle ∨ ∃ e, u.site i = .scan e ∧ e ≠ d

theorem Off.same (off : Off u d i) :
    ReadAt u d i ∧ board u d (i+1) = board u d i := by
  have absent : u.site i ≠ .scan d := by
    rcases off with empty|⟨e,eq,ne⟩
    · simp [empty]
    rw [eq]; exact fun h => ne (Site.scan.inj h)
  refine ⟨⟨?_,?_,?_⟩,Extra.scanFrame d i absent⟩
  · rintro s w ⟨t,site,_⟩
    rcases off with idle|⟨e,scan,_⟩
    · rw [idle] at site; contradiction
    rw [scan] at site; contradiction
  · intro s r ask; exact (absent (reportSite ask)).elim
  intro loc; exact (absent loc).elim

theorem quietRange (le : i ≤ n) (off : ∀ j, i ≤ j → j < n → Off u d j)
    (early : Reads u d i) : Reads u d n ∧ board u d n = board u d i := by
  induction le with
  | refl => exact ⟨early,rfl⟩
  | @step m lo ih =>
    obtain ⟨ok,prev⟩ := ih (fun j a b => off j a (by omega))
    obtain ⟨next,eq⟩ := (off m lo (Nat.lt_succ_self _)).same
    exact ⟨nextReads ok next,eq.trans prev⟩

theorem Good.resumeFrom (good : Good (board u d n)) (init : u.state 0 = World.initial a)
    (ok : Reads u d n) (now : FreshAfter u n) : ∀ i, ReadAt u d i := by
  rcases good with stop | compat
  · intro i
    by_cases earlier : i < n
    · exact ok i earlier
    have le := Nat.le_of_not_gt earlier
    constructor
    · intro s w _
      refine ⟨i,Nat.le_refl i,?_⟩
      rw [now i le]; rfl
    · intro s r _
      refine ⟨i,Nat.le_refl i,?_⟩
      rw [raw,now i le]
      exact (Nat.min_self _).symm
    intro _ live
    exact (Bool.false_ne_true (live.symm.trans ((u.grows le).exited d stop))).elim
  exact resume init ok compat now

structure Plan (u : Run a) (d : D) (n k m : Nat) : Prop where
  lo : n ≤ k
  hi : k+2 ≤ m
  first : u.offer k = pulse d
  second : u.offer (k+1) = pulse d
  before : ∀ j, n ≤ j → j < k → Off u d j
  after : ∀ j, k+2 ≤ j → j < m → Off u d j
  current : FreshAfter u m

variable {finish : Nat} {w' : Run a}

theorem Plan.repaired (plan : Plan u d n k finish) (init : u.state 0 = World.initial a)
    (old : Reads u d n) (can : Viable (board u d n)) : ∀ i, ReadAt u d i := by
  obtain ⟨past,eq⟩ := quietRange plan.lo plan.before old
  obtain ⟨later,ok⟩ := twoPulses init past (eq.symm ▸ can) plan.first plan.second
  obtain ⟨prefixOk,again⟩ := quietRange plan.hi plan.after later
  rw [←again] at ok
  exact ok.resumeFrom init prefixOk plan.current

def Possible (u : Run a) (d : D) (n : Nat) := Reads u d n ∧ Viable (board u d n)

theorem transfer (same : Same u w' n) (init : u.state 0 = World.initial a)
    (ok : Possible u d n) : Possible w' d n := by
  refine ⟨same.reads init ok.1,?_⟩
  rw [board,←same.state (Nat.le_refl _)]
  exact ok.2

theorem forced (same : Same u w' n) (le : n ≤ i) (endAt : Complete a (w'.cut i))
    (done : Exact w' c d i) : Possible u d n := by
  obtain ⟨_,_,h⟩ := done
  exact transfer same.symm h.init ⟨fun j lt => h.reads j (Nat.lt_of_lt_of_le lt le),required h le endAt⟩

theorem extendChosen (path : Coupled u c d n t fs) (ok : ∀ i, ReadAt u d i) (le : n ≤ i) :
    ∃ q xs, Coupled u c d i q (fs ++ xs) ∧ Segment a c d t q xs := by
  induction le with
  | refl => exact ⟨t,[],by rw [List.append_nil]; exact path,.initial⟩
  | @step j _ ih =>
    obtain ⟨p,xs,current,first⟩ := ih
    obtain ⟨q,ys,last,_,_,next⟩ := current.step (ok j)
    exact ⟨q,xs ++ ys,by rw [←List.append_assoc]; exact next,concat first last⟩

#assert_proof_axioms Plan.repaired
#assert_proof_axioms forced
#assert_proof_axioms extendChosen
end Recovery
end Q1.Progress.CreditBridge.Lift
