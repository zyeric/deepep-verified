import ProgressResult

/-! An instruction scheduling interface indexed by a fixed set of roles.
There is no token index, data value or successful outcome in this index.
Admission and the two contending lanes of a warp can wait separately. -/
namespace Q1.Progress

inductive Worker
  | reserve (s : S) (w : W)
  | lane (s : S) (w : W) (d : D)
  | submit (d : D) (s : S)
  | run (d : D) (r : R)
  | receive (d : D) (r : R)
  | scan (d : D)
  deriving DecidableEq

def Site.worker : Site → Option Worker
  | .start s t => some (.reserve s (Input.warp t))
  | .mark s t d => some (.lane s (Input.warp t) d)
  | .submit d s => some (.submit d s)
  | .run d r => some (.run d r)
  | .receive d r => some (.receive d r)
  | .scan d => some (.scan d)
  | _ => none

namespace Tx
variable {a : Input} {x y : Tx} {s : S} {t v : Nat}

structure Current (a : Input) (s : S) (x : Tx) (t : Nat) : Prop where
  bound : t < a.count s
  prior : x.prior a s t
  unfinished : ¬ x.done a s t

theorem Same.symm (h : Same a s x y) : Same a s y x :=
  ⟨fun i lt => (h.packed i lt).symm,fun d i lt => (h.claimed d i lt).symm,
    fun d i lt => (h.covered d i lt).symm⟩

theorem Current.minimal (h : Current a s x t) (g : Current a s y v)
    (same : Same a s x y) (warp : Input.warp t = Input.warp v) : v ≤ t := by
  apply Nat.le_of_not_gt
  intro earlier
  have before := g.prior t (List.mem_range.mpr earlier) warp
  exact h.unfinished ⟨(same.packed t h.bound).trans before.1,fun d hit =>
    (same.covered d _ (a.ticket_lt hit)).mpr (before.2 d hit)⟩

theorem Current.unique (h : Current a s x t) (g : Current a s y v)
    (same : Same a s x y) (warp : Input.warp t = Input.warp v) : t = v :=
  Nat.le_antisymm (g.minimal h same.symm warp.symm) (h.minimal g same warp)

end Tx

namespace World
variable {a : Input} {x y : World} {s : S} {t : Nat} {d : D}

theorem startCurrent (h : x.waiting a (.start s t)) : Tx.Current a s (x.tx s) t :=
  ⟨h.1,h.2.2,fun done => Bool.false_ne_true (h.2.1.symm.trans done.1)⟩

theorem markCurrent (v : x.Sound a) (h : x.waiting a (.mark s t d)) :
    Tx.Current a s (x.tx s) t := by
  obtain ⟨lt,prior,_⟩ := (v.tx s).admitted _ h.2.1
  exact ⟨lt,prior,fun done => h.2.2 (done.2 d h.1)⟩

/-- Two outstanding jobs cannot share one worker under the same sender
milestones. This holds at a single time and across a settled suffix. -/
theorem uniqueWorker {k l : Site} {w : Worker} (vx : x.Sound a) (vy : y.Sound a)
    (same : ∀ s, Tx.Same a s (x.tx s) (y.tx s)) (hk : x.waiting a k) (hl : y.waiting a l)
    (one : k.worker = some w) (two : l.worker = some w) : k = l := by
  have eq := one.trans two.symm
  cases k <;> cases l <;> simp [Site.worker] at one two eq ⊢
  · obtain ⟨rfl,warp⟩ := eq
    exact ⟨rfl,(startCurrent hk).unique (startCurrent hl) (same _) warp⟩
  · obtain ⟨rfl,warp,rfl⟩ := eq
    exact ⟨rfl,(markCurrent vx hk).unique (markCurrent vy hl) (same _) warp,rfl⟩
  all_goals exact eq

end World

namespace Run
variable {a : Input} {u : Run a}

def Workers (u : Run a) : Prop :=
  ∀ w, Weak (fun i => ∃ k, k.worker = some w ∧ (u.state i).waiting a k)
    (fun i => (u.site i).worker = some w ∧ (u.state i).waiting a (u.site i))

theorem Workers.scheduled (h : u.Workers) : u.FairKind .instruction := by
  intro k kind t active
  have defined : ∃ w, k.worker = some w := by
    have wait := active t (Nat.le_refl _)
    cases k <;> simp [Site.kind,Site.worker,World.waiting] at kind wait ⊢
  obtain ⟨w,key⟩ := defined
  obtain ⟨i,late,hit,waiting⟩ := h w t (fun i hi => ⟨k,key,active i hi⟩)
  have self (s) : Tx.Same a s ((u.state i).tx s) ((u.state i).tx s) :=
    ⟨fun _ _ => rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨i,late,World.uniqueWorker (u.sound i) (u.sound i) self waiting (active i late) hit key⟩

theorem workers_iff : u.Workers ↔ u.FairKind .instruction := by
  refine ⟨Workers.scheduled,?_⟩
  intro scheduled w t active
  have milestones (s : S) : Eventually (fun n => ∀ i j, n ≤ i → n ≤ j →
      Tx.Same a s ((u.state i).tx s) ((u.state j).tx s)) := by
    obtain ⟨n,fixed⟩ := Tx.settle a s (fun i => (u.move i).jobs s)
    exact ⟨n,fun _ hi i j li lj => fixed i j (by omega) (by omega)⟩
  obtain ⟨n,stable⟩ := Eventually.fin _ milestones
  let m := max n t
  have later : t ≤ m := Nat.le_max_right _ _
  obtain ⟨k,key,on⟩ := active m later
  have kind : k.kind = .instruction := by
    cases k <;> simp [Site.kind,Site.worker] at key ⊢
  have enabled (i) (hi : m ≤ i) : (u.state i).waiting a k := by
    obtain ⟨l,slot,waiting⟩ := active i (Nat.le_trans later hi)
    have same := fun s => stable m (Nat.le_max_left _ _) s m i (Nat.le_refl _) hi
    have eq := World.uniqueWorker (u.sound m) (u.sound i) same on waiting key slot
    exact eq.symm ▸ waiting
  obtain ⟨i,hi,hit⟩ := scheduled k kind m enabled
  exact ⟨i,Nat.le_trans later hi,by dsimp only; rw [hit]; exact ⟨key,enabled _ hi⟩⟩

theorem workerFinish (workers : u.Workers) (visibility : u.Visible)
    (delivery : u.FairKind .transport) (copies : u.FairKind .copy) :
    Eventually (fun i => Complete a (u.cut i)) :=
  Fair.terminates ⟨workers.scheduled,visibility,delivery,copies⟩

#assert_proof_axioms World.uniqueWorker
#assert_proof_axioms workers_iff
#assert_proof_axioms workerFinish
end Run
end Q1.Progress
