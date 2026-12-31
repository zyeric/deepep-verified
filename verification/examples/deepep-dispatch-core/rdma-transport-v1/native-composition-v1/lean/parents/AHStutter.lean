import AHNecessary

/-! Link, port, and stopped fields are constant if every projected
action list is empty. The local joined bit is accounted for separately. -/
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


def Silent (u : Run a) (i : Nat) := ∀ d s, expected u d s i = []

theorem Silent.board (h : Silent u i) (d : D) (s : S) (j : Nat)
    (on : covered (u.state (i+1)) d s j) : covered (u.state i) d s j := by
  apply Classical.byContradiction
  intro miss
  have mark : Mark u d s i j := ⟨miss,on⟩
  obtain ⟨t,_,ticket,site,_⟩ := markSite u d s mark
  have one := expectLand mark site ticket
  rw [h d s] at one
  contradiction

theorem Silent.ready (h : Silent u i) (d : D) (s : S) :
    (u.state (i+1)).ready d s = (u.state i).ready d s := by
  apply Nat.le_antisymm _ ((u.mono i).link d s).ready
  apply Nat.le_of_not_gt
  intro early
  exact (((u.sound i).tx s).lane d).firstHole (h.board d s _ (.inl early))

theorem Silent.wire (h : Silent u i) (d : D) (s : S) :
    let a := (u.state i).wire d s
    let b := (u.state (i+1)).wire d s
    b.sent = a.sent ∧ b.published = a.published ∧ b.applied = a.applied := by
  intro x y
  have silent := h d s
  simp only [expected,controls,List.append_eq_nil_iff] at silent
  have no : wireTags x y = [] := silent.1.1.2
  simp only [wireTags,List.append_eq_nil_iff,List.replicate_eq_nil_iff] at no
  have sent : x.sent ≤ y.sent := ((u.mono i).link d s).sent
  have visible : x.published ≤ y.published := ((u.mono i).link d s).published
  have paid : x.applied ≤ y.applied := ((u.mono i).link d s).applied
  obtain ⟨⟨amount,post⟩,applied⟩ := no
  split at post <;> first | contradiction | skip
  split at applied <;> first | contradiction | skip
  exact ⟨by omega,by omega,by omega⟩

theorem Silent.scan (h : Silent u i) (d : D) :
    ((u.state (i+1)).scan d).issued = ((u.state i).scan d).issued ∧
    ((u.state (i+1)).scan d).exited = ((u.state i).scan d).exited := by
  by_cases atScan : u.site i = .scan d
  · have nil := (expectedScan atScan 0).symm.trans (h d 0)
    rw [Extra.scanStep d i atScan]
    unfold CreditBridge.board scanTags at nil
    simp only [Scanner.tick]
    split
    · exact ⟨rfl,rfl⟩
    · rename_i live
      rw [ite_eq_right live] at nil
      split
      · cases ((u.state i).scan d).flags <;> exact ⟨rfl,rfl⟩
      · rename_i last
        rw [dite_eq_right last] at nil
        contradiction
  rw [Extra.scanFrame d i atScan]
  exact ⟨rfl,rfl⟩

theorem Silent.link (h : Silent u i) (d : D) (s : S) :
    (u.cut (i+1)).link d s = (u.cut i).link d s := by
  obtain ⟨sent,pub,head⟩ := h.wire d s
  simp only [Run.cut,World.cut,World.tails,World.heads,h.ready,sent,pub,head,(h.scan d).1]

theorem quietEndpoint (a : Input) (d : D) (r : R) (x : Endpoint) (pub : S → Nat) (op : PortOp)
    (silent : peerTags x r (x.event a d r pub op) op = []) :
    (x.tick a d r pub op).port = x.port := by
  cases op with
  | rest => rfl
  | receive =>
    simp only [Endpoint.tick]
    split <;> rfl
  | finishRead =>
    cases eq : x.copying with
    | none => simp [Endpoint.tick,eq]
    | some k => simp [Endpoint.event,peerTags,eq] at silent
  | run | waitCopy =>
    simp only [Endpoint.event] at silent
    split at silent
    all_goals first | contradiction | simp_all [Endpoint.tick,peerTags]

theorem Silent.ports (h : Silent u i) (d : D) (r : R) :
    (u.cut (i+1)).port d r = (u.cut i).port d r := by
  have quiet : ownerTags a d (u.state i) (u.site i) (u.values i) = [] :=
    (List.append_eq_nil_iff.mp (h d 0)).2
  rw [Run.cut,Run.cut,u.next]
  change (((u.state i).endp d r).tick a d r ((u.state i).tails d)
    ((u.site i).port (u.values i) d r)).port = _
  rcases selectRow a d (u.state i) (u.site i) (u.values i) with ⟨off,_⟩ | ⟨j,other,_,eq⟩
  · rw [off]; rfl
  by_cases same : r = j
  · subst j; rw [eq] at quiet; exact quietEndpoint _ _ _ _ _ _ quiet
  rw [other _ same]; rfl

#assert_proof_axioms Silent.link
#assert_proof_axioms Silent.ports
end Q1.Progress.CreditBridge.Lift
