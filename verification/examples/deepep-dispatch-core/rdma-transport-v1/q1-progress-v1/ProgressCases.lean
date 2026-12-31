import ProgressStable

namespace Q1.Progress.Cases

/-- Unequal source lengths and cuts, non-uniform masks, simultaneous
admission to both domains, wraps, short batches and a totally empty chain. -/
def uneven : Launch where
  length s := if s = 0 then 12 else 6
  cut s := if s = 0 then 9 else 2
  mask s d t :=
    if s = 0 then
      if d = 0 then
        if t = 1 then 0 else if t = 7 then 1 else 129
      else if t % 2 = 0 then 5 else 0
    else if d = 0 then if t < 2 then 0 else 2
    else if t = 1 then 0 else 128

def vacant : Launch := ⟨fun _ => 0,fun _ => 0,fun _ _ _ => 0,0⟩
def omitted : Launch := ⟨fun _ => 3,fun _ => 1,fun _ _ _ => 0,0⟩
def single : Launch := ⟨fun s => if s = 0 then 1 else 0,fun _ => 1,fun _ _ _ => 1,0⟩

abbrev left := uneven.slice 0
abbrev right := uneven.slice 1

theorem geometry :
    left.total 0 0 = 8 ∧ left.total 1 0 = 5 ∧ left.total 0 1 = 0 ∧ left.total 1 1 = 1 ∧
    right.total 0 0 = 3 ∧ right.total 1 0 = 1 ∧ right.total 0 1 = 4 ∧ right.total 1 1 = 4 ∧
    left.rows 0 0 = 8 ∧ left.rows 0 7 = 7 ∧ left.rows 0 4 = 0 ∧
    left.rows 1 2 = 5 ∧ left.rows 1 7 = 1 ∧ right.rows 0 1 = 4 ∧
    left.ticket 0 0 7 = 6 ∧ Input.warp 7 = 0 ∧ right.first 0 = 9 := by decide +kernel

def cold : Cut :=
  ⟨fun _ => false,fun _ _ => ⟨0,0,0,0,0⟩,fun _ _ => ⟨fun _ => 0,0,false,0,0,0⟩,
    fun _ => false⟩

theorem coldValid (a : Input) : Valid a cold := by
  refine ⟨fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩,
    fun _ _ => ⟨⟨_,.initial,rfl,rfl,rfl⟩,Nat.le_refl _,by simp [cold]⟩,
    fun _ _ _ => Nat.le_refl _,fun _ _ _ => Nat.le_refl _,?_,?_⟩ <;> simp [cold]

theorem coldReady : Ready left cold (.pack 0) := ⟨rfl,fun _ _ => by change 0 < 4; decide⟩

theorem noService : ¬ Service left (fun _ => cold) := by
  intro unfair
  obtain ⟨_,_,neq⟩ := unfair (.pack 0) 0 (fun _ _ => coldReady)
  exact neq rfl

theorem nonemptyCut :
    Valid left cold ∧ ¬ Complete left cold ∧ ∃ k, Ready left cold k := by
  refine ⟨coldValid left,fun h => Bool.false_ne_true (h.joined 0),?_⟩
  exact Classical.byContradiction fun no => Bool.false_ne_true
    ((noStall (coldValid left) (fun k enabled => no ⟨k,enabled⟩)).joined 0)

#assert_proof_axioms geometry
#assert_proof_axioms nonemptyCut
#assert_proof_axioms noService
end Q1.Progress.Cases
