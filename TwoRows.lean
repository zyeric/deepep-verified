import ODSpec

/- One token from rank 10, peer index 2 in domain 1.
   The receiver rows below are explicit test inputs to the real specification.
   This example does not execute the transport protocol. -/
namespace TwoRows
open Q1.OccurrenceDelivery

def partition : Layout where
  lo z := 4 * (8 * z.1.val + z.2.val)
  width _ := 4

def input : Batch where
  length s := if s.val = 1 then 1 else 0
  idx _ k := [5, 6, 7, 13][k.val]!
  weightBits _ k := [10, 20, 30, 40][k.val]!

def rankOne (b c : Nat) : Row where
  dst := (0, 1)
  tok := (1, 0)
  idx k := [1, 2, 3, -1][k.val]!
  weightBits k := [10, b, c, 0][k.val]!

def rankThree : Row where
  dst := (0, 3)
  tok := (1, 0)
  idx k := [-1, -1, -1, 1][k.val]!
  weightBits k := [0, 0, 0, 40][k.val]!

def correct := [rankOne 20 30, rankThree]
def swapped := [rankOne 30 20, rankThree]

-- This is the same tagged permutation used by Delivery.tagged.
def matchesInput (rows : List Row) : Prop :=
  (received rows).Perm ((sent input).map (encode partition))

-- Two rows carry all four selections. Even a reversal of the row list works.
theorem delivered : matchesInput correct := by
  exact List.Perm.refl _

theorem reversed : matchesInput correct.reverse := by
  exact List.perm_append_comm (l₁ := rankThree.expand) (l₂ := (rankOne 20 30).expand)

-- The wrong output has exactly as many rows and valid selections.
theorem countsAgree : swapped.length = correct.length ∧
    (validReceived swapped).length = (validSent input).length := by
  decide

-- Rank 1 must receive local expert 2 at position 1 with weight bits 20.
def second : Wire := ⟨(0, 1), (1, 0), 1, 2, 20⟩

theorem swapRejected : ¬ matchesInput swapped := by
  intro h
  have expected : second ∈ (sent input).map (encode partition) := by decide
  have missing : second ∉ received swapped := by decide
  exact missing (h.mem_iff.mpr expected)

end TwoRows
