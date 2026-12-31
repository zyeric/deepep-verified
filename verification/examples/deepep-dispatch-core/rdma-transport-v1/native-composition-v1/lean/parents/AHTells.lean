import AHIndex

/-! Recover the real B operation behind a column's reader and ballot
tags. In particular a positive flag is a retired read, not a head
load. The head case records both the requested word and its value. -/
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


def Tells (u : Run a) (d : D) (s : S) (i : Nat) : Tag → Prop
  | .row r e => u.event d r i = some e
  | .head r k => RangeVote u d s r i k ∧
      (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) ∧ raw u d s r i = k
  | .flag r positive => positive = true → RangeVote u d s r i (a.total d s) ∧
      (u.state i).asks a (activeLane s) (u.site i) = some (.retired d r) ∧
      u.values i (.retired d r) (activeLane s) ≠ 0 ∧ ((u.state i).ports d r).retired = true
  | .close => u.site i = .scan d ∧ (board u d i).exited = false ∧ (board u d i).cursor = 8
  | _ => True

theorem tellsOwner (mem : b ∈ ownerTags a d (u.state i) (u.site i) (u.values i)) :
    Tells u d s i b := by
  rcases selectRow a d (u.state i) (u.site i) (u.values i) with ⟨_,off⟩ | ⟨r,_,_,eq⟩
  · rw [off] at mem; contradiction
  rw [eq] at mem
  change b ∈ peerTags _ _ (u.event d r i) _ at mem
  cases ev : u.event d r i with
  | some e =>
    rw [ev,peerTags] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ev
  | none =>
    rw [ev] at mem
    unfold peerTags at mem
    simp only at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      trivial
    contradiction

theorem tellsScan (here : u.site i = .scan d)
    (mem : b ∈ scanTags s (board u d i) ((u.state i).ports d) (scanRead (u.values i) d)) :
    Tells u d s i b := by
  simp only [scanTags] at mem
  split at mem
  · contradiction
  rename_i h
  have live := Bool.eq_false_iff.mpr h
  split at mem
  · rename_i lo
    let r : R := ⟨(board u d i).cursor,lo⟩
    cases flag : (board u d i).flags with
    | none =>
      simp only [flag,List.mem_singleton] at mem
      subst b
      intro yes
      obtain ⟨seen,on⟩ := Bool.and_eq_true_iff.mp yes
      have current := (((u.sound i).endp d r).bounds.ended on).2.2 s
      have ask : (u.state i).asks a (activeLane s) (u.site i) = some (.retired d r) := by
        simp [World.asks,here,r,board,show ((u.state i).scan d).exited = false from live,
          show ((u.state i).scan d).cursor < 8 from lo,show ((u.state i).scan d).flags = none from flag]
      have bit : u.values i (.retired d r) (activeLane s) ≠ 0 := of_decide_eq_true seen
      exact ⟨⟨here,rfl,Nat.le_of_eq current.symm,.inl ⟨ask,bit,on⟩⟩,ask,bit,on⟩
    | some f =>
      simp only [flag,scanRead,lane_source_active] at mem
      split at mem
      · contradiction
      rename_i missed
      obtain rfl := List.mem_singleton.mp mem
      have ask : (u.state i).asks a (activeLane s) (u.site i) = some (.report d r s) := by
        simp [World.asks,here,r,board,show ((u.state i).scan d).exited = false from live,
          show ((u.state i).scan d).cursor < 8 from lo,
          show ((u.state i).scan d).flags = some f from flag,missed,lane_source_active]
      exact ⟨⟨here,rfl,Nat.min_le_right _ _,.inr ⟨ask,Nat.le_refl _⟩⟩,ask,rfl⟩
  · rename_i full
    have bound : (board u d i).cursor ≤ 8 := (((u.sound i).scan d).columns s).cursorBound
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨here,live,by omega⟩

theorem tellsTx (mem : b ∈ txTags u d s i) : Tells u d s i b := by
  rcases List.mem_append.mp mem with poll|mark
  · cases h : u.site i <;> rw [h,pollTags] at poll <;> try contradiction
    split at poll
    · obtain rfl := List.mem_singleton.mp poll; trivial
    contradiction
  cases h : u.site i <;> rw [h,markTags] at mark <;> try contradiction
  split at mark
  · obtain rfl := List.mem_singleton.mp mark; trivial
  contradiction

theorem tellsWire {x y : Wire} (mem : b ∈ wireTags x y) : Tells u d s i b := by
  simp only [wireTags,List.mem_append,List.mem_replicate] at mem
  rcases mem with ((⟨_,eq⟩|post)|pay)
  · subst b; trivial
  · split at post
    · obtain rfl := List.mem_singleton.mp post; trivial
    contradiction
  split at pay
  · obtain rfl := List.mem_singleton.mp pay; trivial
  contradiction

theorem tells (mem : b ∈ expected u d s i) : Tells u d s i b := by
  simp only [expected,controls,List.mem_append] at mem
  rcases mem with (((tx|wire)|scan)|owner)
  · exact tellsTx tx
  · exact tellsWire wire
  · split at scan
    · exact tellsScan (by assumption) scan
    contradiction
  exact tellsOwner owner

#assert_proof_axioms tells
end Q1.Progress.CreditBridge.Lift
