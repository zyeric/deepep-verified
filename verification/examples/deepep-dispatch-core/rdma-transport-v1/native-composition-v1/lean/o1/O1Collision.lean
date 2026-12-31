import O1Tapes

/-! A finite discriminator inside two fair continuations of the same input.
The offers at positions 13 and 14 establish the differing first writers. -/
namespace Q1.Progress.Output.Tapes
def counts (v : Pair.Trace twin) (n : Nat) :=
  let u := v.channel 0
  (chose u 0 0 0 n,chose u 0 0 1 n,issued u 0 0 n,posted u 0 0 n,taken u 0 0 n)

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

theorem sameCounts : counts left 32 = (1,1,2,2,2) ∧ counts right 32 = (1,1,2,2,2) := by
  decide +kernel

theorem copiesL : Copy (left.channel 0) 0 0 0 0 0 14 ∧ Copy (left.channel 0) 0 0 1 0 1 25 := by
  constructor <;> constructor <;> decide +kernel

theorem copiesR : Copy (right.channel 0) 0 0 1 0 0 13 ∧ Copy (right.channel 0) 0 0 0 0 1 25 := by
  constructor <;> constructor <;> decide +kernel

def firstL : Item := ⟨⟨0,0⟩,0,0,0,14⟩
def firstR : Item := ⟨⟨0,0⟩,1,0,0,13⟩
def lastL : Item := ⟨⟨0,1⟩,1,0,0,25⟩
def lastR : Item := ⟨⟨0,1⟩,0,0,0,25⟩

theorem actual : Actual left 0 0 32 firstL ∧ Actual right 0 0 32 firstR ∧
    Actual left 0 0 32 lastL ∧ Actual right 0 0 32 lastR := by
  have l : taken (left.channel 0) 0 0 32 = 2 :=
    congrArg (fun x => x.2.2.2.2) sameCounts.1
  have r : taken (right.channel 0) 0 0 32 = 2 :=
    congrArg (fun x => x.2.2.2.2) sameCounts.2
  exact ⟨⟨by decide +kernel,rfl,copiesL.1,Nat.lt_of_lt_of_eq (show 0 < 2 by decide) l.symm⟩,
    ⟨by decide +kernel,rfl,copiesR.1,Nat.lt_of_lt_of_eq (show 0 < 2 by decide) r.symm⟩,
    ⟨by decide +kernel,rfl,copiesL.2,Nat.lt_of_lt_of_eq (show 1 < 2 by decide) l.symm⟩,
    ⟨by decide +kernel,rfl,copiesR.2,Nat.lt_of_lt_of_eq (show 1 < 2 by decide) r.symm⟩⟩

theorem counterexample :
    left.Fair ∧ right.Fair ∧ counts left 32 = counts right 32 ∧
    firstL.point = firstR.point ∧ firstL.key twin ≠ firstR.key twin ∧
    firstL.row twin 0 0 = 0 ∧ firstR.row twin 0 0 = 1 ∧
    recover left 0 0 32 ⟨0,0⟩ = some firstL ∧ recover right 0 0 32 ⟨0,0⟩ = some firstR :=
  ⟨Native.extendFair _ _,Native.extendFair _ _,sameCounts.1.trans sameCounts.2.symm,
   rfl,by decide +kernel,rfl,rfl,readItem rfl actual.1,readItem rfl actual.2.1⟩

theorem wrongSource : ¬ Actual left 0 0 32 firstR ∧ ¬ Actual right 0 0 32 firstL := by
  constructor
  · intro h; exact counterexample.2.2.2.2.1 (congrArg (Item.key twin) (actual.1.byPoint h rfl))
  · intro h; exact counterexample.2.2.2.2.1 (congrArg (Item.key twin) (h.byPoint actual.2.1 rfl))

#assert_proof_axioms actual
#assert_proof_axioms counterexample
#assert_proof_axioms wrongSource
end Q1.Progress.Output.Tapes
