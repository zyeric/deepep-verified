import AHTransmit

/-! Map one actual submission to consecutive unit advances, a dequeued
tail to one publication, and the reverse queue head to its own issue.
A grant appended by the current scan cannot be consumed in this stage. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit (release)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat} {z : F} {g : Spec 8}

theorem releaseBlock (k : Nat) (ready : ∀ j, j < z.ready + k → z.installed j = true) :
    Local g z (release z k) (List.replicate k .advance) := by
  induction k with
  | zero => exact Local.nil _ _
  | succ k ih =>
    have step : Step g (release z k) .advance (release z (k+1)) :=
      .advance (ready _ (Nat.lt_succ_self _))
    rw [List.replicate_succ']
    exact (ih (fun j lt => ready j (by omega))).join
      (Local.single step (by intro _ _ bad; cases bad))

def network (u : Run a) (i : Nat) (d : D) (s : S) :=
  ((u.state i).wire d s).attempt (a.total d s) ((u.state i).ready d s)
    ((u.site i).wire (u.values i) d s)

def afterWire (u : Run a) (i : Nat) : World :=
  {afterTx u i with wire := network u i}

def newWire (x : World) (w : Wire) (d : D) (s : S) : World :=
  {x with wire := fun p q => if p = d ∧ q = s then w else x.wire p q}

theorem wireNoop (w : Wire) : wireTags w w = [] := by simp [wireTags]

theorem wireOnly {x : World} {w : Wire} {ready n issued : Nat}
    (h : Fields d s x z) (before : w = x.wire d s) (atHead : issued = (x.scan d).issued s)
    (ok : w.Sound n ready issued) (full : ∀ j, j < ready → z.installed j = true)
    (op : WireOp) (g : Spec 8) :
    ∃ y, Local g z y (wireTags w (w.attempt n ready op)) ∧
      Fields d s (newWire x (w.attempt n ready op) d s) y := by
  subst w; subst issued
  have rest : ∃ y, Local g z y (wireTags (x.wire d s) (x.wire d s)) ∧
      Fields d s (newWire x (x.wire d s) d s) y := by
    refine ⟨z,by rw [wireNoop]; exact Local.nil _ _,?_⟩
    have eq : newWire x (x.wire d s) d s = x := by
      have funEq : (fun p q => if p = d ∧ q = s then x.wire d s else x.wire p q) = x.wire := by
        funext p q
        split
        · rename_i eq; rw [eq.1,eq.2]
        · rfl
      simp [newWire,funEq]
    rw [eq]; exact h
  cases op with
  | rest => exact rest
  | submit read =>
    simp only [Wire.attempt]
    split
    · rename_i active
      let stop := min ((x.wire d s).sent+2) (min read ready)
      let k := stop - (x.wire d s).sent
      have final : z.ready + k = stop := by unfold k stop; rw [h.sent]; omega
      have limit : stop ≤ ready := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      have path := releaseBlock (g := g) (z := z) k
        (fun j lt => full j (Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_of_eq final) limit)))
      refine ⟨release z k,?_,?_⟩
      · simpa [wireTags,k,stop] using path
      · refine ⟨h.lane,h.bits,?_,?_,?_,h.cache,h.scanner,?_⟩
        · simpa [release,newWire,stop] using final
        · simpa [release,newWire] using h.published
        · simpa [release,newWire] using h.applied
        · simpa [release,newWire] using h.queue
    · exact rest
  | deliver =>
    simp only [Wire.attempt]
    cases buf : (x.wire d s).data with
    | nil => exact rest
    | cons m rest =>
      have q := ok.data
      rw [buf] at q
      have edges : (x.wire d s).published < m ∧ m ≤ (x.wire d s).sent := by
        generalize (x.wire d s).published = lo, (x.wire d s).sent = hi at q ⊢
        cases q with | cons lt tail => exact ⟨lt,tail.bound⟩
      let y : F := {z with published := m, now := z.now+1}
      have edge : Step g z (.post m) y :=
        .post (Nat.le_trans (Nat.le_of_eq h.published) (Nat.le_of_lt edges.1))
          (Nat.le_trans edges.2 (Nat.le_of_eq h.sent.symm))
      refine ⟨y,?_,⟨h.lane,h.bits,?_,?_,?_,h.cache,h.scanner,?_⟩⟩
      · simpa [wireTags,edges.1,tag] using Local.single edge (by intro _ _ bad; cases bad)
      · simpa [newWire,y] using h.sent
      · simp [newWire,y]
      · simpa [newWire,y] using h.applied
      · simpa [newWire,y] using h.queue
  | apply =>
    simp only [Wire.attempt]
    cases buf : (x.wire d s).grants with
    | nil => exact rest
    | cons m rest =>
      have q := ok.grants
      rw [buf] at q
      have lt : (x.wire d s).applied < m := by
        generalize (x.wire d s).applied = lo, (x.scan d).issued s = hi at q ⊢
        cases q with | cons lt _ => exact lt
      have grants := h.queue
      rw [buf] at grants
      obtain ⟨p,mem,lo,hi,tail⟩ := grants.pop
      have edge : Step g z (.applyCredit p) (z.arrive p) :=
        .applyCredit mem (lo.trans h.applied.symm)
      refine ⟨z.arrive p,?_,⟨h.lane,h.bits,?_,?_,?_,h.cache,h.scanner,?_⟩⟩
      · simpa [wireTags,lt,tag,lo,hi] using Local.single edge (by intro _ _ bad; cases bad)
      · simpa [newWire,State.arrive] using h.sent
      · simpa [newWire,State.arrive] using h.published
      · simp [newWire,State.arrive,lo,hi,h.applied]; omega
      · simpa [newWire,State.arrive] using tail

theorem creditFrame (x y : Wire) (a b : Nat) :
    wireTags x (y.credit a b) = wireTags x y := by
  unfold Wire.credit; split <;> rfl

theorem wireMove (h : Fields d s (afterTx u i) z) (c : D) :
    ∃ y, Local (spec a c d s) z y
      (wireTags ((u.state i).wire d s) ((u.state (i+1)).wire d s)) ∧
      Fields d s (afterWire u i) y := by
  have full (j) (lt : j < (u.state i).ready d s) : z.installed j = true :=
    (h.bits j).mpr ((((u.move i).jobs s).lane d).marked j (.inl lt))
  obtain ⟨y,path,f⟩ := wireOnly (n := a.total d s) h rfl rfl
    ((u.sound i).wire d s) full ((u.site i).wire (u.values i) d s) (spec a c d s)
  refine ⟨y,?_,⟨f.lane,f.bits,?_,?_,?_,f.cache,f.scanner,?_⟩⟩
  · rw [u.next]
    simp only [World.advance,creditFrame]
    exact path
  · simpa [afterWire,newWire,network,afterTx] using f.sent
  · simpa [afterWire,newWire,network,afterTx] using f.published
  · simpa [afterWire,newWire,network,afterTx] using f.applied
  · simpa [afterWire,newWire,network,afterTx] using f.queue

#assert_proof_axioms wireOnly
#assert_proof_axioms wireMove
end Q1.Progress.CreditBridge.Lift
