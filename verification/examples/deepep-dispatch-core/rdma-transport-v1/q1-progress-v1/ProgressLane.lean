import ProgressStable
import WindowSemantics

namespace Q1.Progress
open DeepEPWindow32

/-- An acquired lock retains the dense ordinal of its holder. The owner
can release independently of every other destination. -/
structure Lane where
  board : State := {}
  held : Option Nat := none
  deriving DecidableEq, Repr

instance (w : State) (i : Nat) : Decidable (w.covers i) := by
  unfold State.covers
  infer_instance

namespace Lane

def claimed (x : Lane) (i : Nat) := x.held = some i ∨ x.board.covers i
instance (x : Lane) (i : Nat) : Decidable (x.claimed i) := by unfold claimed; infer_instance

/-- Neither a failed CAS nor an undefined arithmetic update writes a bit.
The latter branch is proved unreachable from the four-slot discipline. -/
def mark (x : Lane) (i : Nat) : Lane :=
  if x.board.covers i then x
  else match x.held with
    | none => {x with held := some i}
    | some j => if j = i then
        match originalReport x.board i with
        | some b => ⟨b,none⟩
        | none => x
      else x

structure Sound (x : Lane) (permit : Nat → Prop) : Prop where
  hole : x.board.bits.getLsbD 0 = false
  marked : ∀ i, x.board.covers i → permit i
  holder : ∀ i, x.held = some i → permit i ∧ ¬ x.board.covers i

structure Grows (x y : Lane) : Prop where
  ready : x.board.ready ≤ y.board.ready
  marked : ∀ i, x.board.covers i → y.board.covers i
  claimed : ∀ i, x.claimed i → y.claimed i

variable {x y : Lane} {permit more : Nat → Prop} {i head : Nat}

theorem initial (permit : Nat → Prop) : ({} : Lane).Sound permit := by
  refine ⟨rfl,?_,?_⟩ <;> simp [State.covers]

theorem Sound.widen (h : x.Sound permit) (includes : ∀ i, permit i → more i) :
    x.Sound more :=
  ⟨h.hole,fun i marked => includes i (h.marked i marked),
    fun i held => ⟨includes i (h.holder i held).1,(h.holder i held).2⟩⟩

theorem Sound.bound (h : x.Sound permit) (n : Nat) (within : ∀ i, permit i → i < n) :
    x.board.ready ≤ n :=
  Nat.le_of_not_gt fun lt => Nat.lt_irrefl _ (within n (h.marked n (.inl lt)))

theorem Sound.firstHole (h : x.Sound permit) : ¬ x.board.covers x.board.ready := by
  simpa [State.covers] using h.hole

theorem Grows.refl (x : Lane) : x.Grows x :=
  ⟨Nat.le_refl _,fun _ => id,fun _ => id⟩

/-- An arbitrary length stream still has no bit at offset four. In
particular the source's 32-bit all-ones shift cannot be executed here. -/
theorem Sound.offset (h : x.Sound permit) (credit : head ≤ x.board.ready)
    (room : ∀ j, permit j → j < head + 4) (ok : permit i) (miss : ¬ x.board.covers i) :
    x.board.ready ≤ i ∧ i - x.board.ready < 4 ∧
    (x.board.insert i).bits ≠ BitVec.allOnes 32 := by
  have lo := Nat.le_of_not_gt (show ¬ i < x.board.ready from fun e => miss (.inl e))
  have hi := room i ok
  have off : i - x.board.ready < 4 := by omega
  have zero : x.board.bits.getLsbD 4 = false := by
    cases e : x.board.bits.getLsbD 4
    · rfl
    · have seen : x.board.covers (x.board.ready + 4) := .inr (by simpa using e)
      have := room _ (h.marked _ seen)
      omega
  refine ⟨lo,off,?_⟩
  intro full
  have four := congrArg (fun w : Bitmap => w.getLsbD 4) full
  have far : 4 - (i - x.board.ready) ≠ 0 := by omega
  simp at zero
  simp [State.insert,zero,far] at four

theorem Sound.update (h : x.Sound permit) (credit : head ≤ x.board.ready)
    (room : ∀ j, permit j → j < head + 4) (ok : permit i) (miss : ¬ x.board.covers i) :
    ∃ b, originalReport x.board i = some b ∧ b.bits.getLsbD 0 = false ∧
      ∀ j, b.covers j ↔ x.board.covers j ∨ j = i := by
  obtain ⟨lo,hi,notFull⟩ := h.offset credit room ok miss
  have enabled : x.board.ready ≤ i ∧ i - x.board.ready < 32 := ⟨lo,by omega⟩
  have defined := mt (originalReport_undefined_iff enabled).mp (fun e => notFull e.2)
  cases e : originalReport x.board i with
  | none => contradiction
  | some b =>
    have ref : referenceReport x.board i = some b :=
      (originalReport_matches_reference (.inr notFull)).symm.trans e
    exact ⟨b,rfl,referenceReport_preserves_hole h.hole ref,
      referenceReport_covers_exactly h.hole ref⟩

theorem Sound.release (h : x.Sound permit) (credit : head ≤ x.board.ready)
    (room : ∀ j, permit j → j < head + 4) (owner : x.held = some i) :
    (x.mark i).board.covers i ∧ (x.mark i).held = none ∧
    (x.mark i).Sound permit ∧ x.Grows (x.mark i) := by
  obtain ⟨ok,miss⟩ := h.holder _ owner
  obtain ⟨b,orig,hole,exactly⟩ := h.update credit room ok miss
  have result : x.mark i = ⟨b,none⟩ := by simp [mark,miss,owner,orig]
  rw [result]
  refine ⟨(exactly i).mpr (.inr rfl),rfl,⟨hole,?_,by simp⟩,⟨?_,?_,?_⟩⟩
  · intro j done
    rcases (exactly j).mp done with old | rfl
    · exact h.marked _ old
    · exact ok
  · change x.board.ready ≤ b.ready
    by_cases bound : x.board.ready ≤ b.ready
    · exact bound
    have bad := (exactly b.ready).mpr (.inl (.inl (Nat.lt_of_not_ge bound)))
    simp [State.covers] at bad
    simp at hole
    exact (Bool.false_ne_true (hole.symm.trans bad)).elim
  · exact fun j seen => (exactly j).mpr (.inl seen)
  · intro j claim
    apply Or.inr
    apply (exactly j).mpr
    rcases claim with held | seen
    · exact .inr (Option.some.inj (held.symm.trans owner))
    · exact .inl seen

theorem Sound.step (h : x.Sound permit) (credit : head ≤ x.board.ready)
    (room : ∀ j, permit j → j < head + 4) (ok : permit i) :
    (x.mark i).Sound permit ∧ x.Grows (x.mark i) := by
  by_cases miss : x.board.covers i
  · simpa [mark,miss] using And.intro h (Grows.refl x)
  cases owner : x.held with
  | none =>
    have result : x.mark i = {x with held := some i} := by simp [mark,miss,owner]
    rw [result]
    refine ⟨⟨h.hole,h.marked,?_⟩,⟨Nat.le_refl _,fun _ => id,?_⟩⟩
    · intro j eq
      obtain rfl := Option.some.inj eq
      exact ⟨ok,miss⟩
    · intro j claim
      exact .inr (claim.resolve_left (by simp [owner]))
  | some j =>
    by_cases eq : j = i
    · subst j
      exact (h.release credit room owner).2.2
    · simpa [mark,miss,owner,eq] using And.intro h (Grows.refl x)

#assert_proof_axioms Sound.step
#assert_proof_axioms Sound.release
end Lane
end Q1.Progress
