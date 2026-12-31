import AHMinSearch

/-! A change in one specified column forces a label in that exact column.
The run can be stale and the precise F2 projection may have failed already.
This lemma is independent of the scheduling policy and the other source. -/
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


structure ColumnQuiet (u : Run a) (d : D) (s : S) (i : Nat) : Prop where
  quiet : expected u d s i = []

theorem ColumnQuiet.board (h : ColumnQuiet u d s i) (j : Nat)
    (on : covered (u.state (i+1)) d s j) : covered (u.state i) d s j := by
  apply Classical.byContradiction
  intro miss
  have mark : Mark u d s i j := ⟨miss,on⟩
  obtain ⟨t,_,ticket,site,_⟩ := markSite u d s mark
  have one := expectLand mark site ticket
  rw [h.1] at one
  contradiction

theorem ColumnQuiet.ready (h : ColumnQuiet u d s i) :
    (u.state (i+1)).ready d s = (u.state i).ready d s := by
  apply Nat.le_antisymm _ ((u.mono i).link d s).ready
  apply Nat.le_of_not_gt
  intro early
  exact (((u.sound i).tx s).lane d).firstHole (h.board _ (.inl early))

theorem ColumnQuiet.wire (h : ColumnQuiet u d s i) :
    let a := (u.state i).wire d s
    let b := (u.state (i+1)).wire d s
    b.sent = a.sent ∧ b.published = a.published ∧ b.applied = a.applied := by
  intro x y
  have silent := h.1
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

theorem ColumnQuiet.scan (h : ColumnQuiet u d s i) :
    ((u.state (i+1)).scan d).issued = ((u.state i).scan d).issued ∧
    ((u.state (i+1)).scan d).exited = ((u.state i).scan d).exited := by
  by_cases atScan : u.site i = .scan d
  · have nil := (expectedScan atScan s).symm.trans h.1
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

theorem ColumnQuiet.owners (h : ColumnQuiet u d s i) (r : R) :
    ((u.state (i+1)).endp d r).owner = ((u.state i).endp d r).owner := by
  apply u.ignored
  cases eq : u.event d r i with
  | none => rfl
  | some e =>
    have one := expectRow eq s
    rw [h.quiet] at one
    contradiction

theorem ColumnQuiet.same (h : ColumnQuiet u d s i) (c : D) :
    column a (u.state (i+1)) c d s = column a (u.state i) c d s := by
  obtain ⟨sent,pub,head⟩ := h.wire
  simp only [column,World.tails,World.ports,World.heads,Endpoint.port,row,
    h.ready,sent,pub,head,h.scan.1,h.scan.2,h.owners]

theorem moves (change : column a (u.state i) c d s ≠ column a (u.state (i+1)) c d s) :
    ∃ b, b ∈ expected u d s i ∧ Tells u d s i b := by
  cases h : expected u d s i with
  | nil => exact (change ((ColumnQuiet.mk h).same c).symm).elim
  | cons b xs => exact ⟨b,List.mem_cons_self,tells (by rw [h]; exact List.mem_cons_self)⟩

#assert_proof_axioms ColumnQuiet.same
#assert_proof_axioms moves
#print axioms moves
end Q1.Progress.CreditBridge.Lift
