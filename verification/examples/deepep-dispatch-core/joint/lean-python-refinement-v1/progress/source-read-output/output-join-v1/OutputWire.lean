import DispatchSupply

namespace N9.Handoff.Output

inductive View where
  | all | cached
  deriving DecidableEq

-- Distinct tensor allocations, indexed by byte. The cached projection
-- does not contain any of the metadata, index, or weight coordinates.
inductive Loc where
  | base (i : Fin 536)
  | index (k : Fin 4) (hi : Bool) (b : Fin 4)
  | weight (k b : Fin 4)
  deriving DecidableEq

def bulk : Loc → Bool
  | .base i => decide (i.val < 528)
  | _ => false

def active (v : View) (l : Loc) := v = .all ∨ bulk l = true

def crop : View → Row → Row
  | .all, r => r
  | .cached, r => ⟨fun i => if i.val < 528 then r.base i else 0, fun _ => -1, fun _ => 0⟩

def Fits (r : Row) :=
  (∀ i, r.base i < 256) ∧ (∀ k, r.index k = 0 ∨ r.index k = -1) ∧
  ∀ k, r.weight k < 4294967296

theorem expectedFits (src : Source) (rank : Nat) (img : JointReceiver.Image) :
    Fits (expected src rank img) := by
  constructor
  · intro i
    simp only [expected]
    split
    · exact Fin.isLt _
    split <;> apply Nat.mod_lt <;> decide
  constructor
  · intro k; simp only [expected]; split <;> simp
  · intro k; simp only [expected]; split
    · exact Fin.isLt _
    · decide

def bytes (r : Row) : Loc → Nat
  | .base i => r.base i
  | .index k hi b => byteAt ((r.index k % 18446744073709551616).toNat)
      ((if hi then 4 else 0) + b.val)
  | .weight k b => byteAt (r.weight k) b.val

def assemble (a : Fin 4 → Nat) :=
  a 0 + 256 * a 1 + 65536 * a 2 + 16777216 * a 3

def signed (lo hi : Fin 4 → Nat) : Int :=
  let x : Int := ↑(assemble lo) + 4294967296 * ↑(assemble hi)
  if x < 9223372036854775808 then x else x - 18446744073709551616

def decode (v : View) (a : Loc → Nat) : Row :=
  crop v ⟨fun i => a (.base i),
    fun k => signed (fun b => a (.index k false b)) (fun b => a (.index k true b)),
    fun k => assemble (fun b => a (.weight k b))⟩

theorem recover {r : Row} (fit : Fits r) (v : View) :
    decode v (bytes r) = crop v r := by
  unfold decode
  apply congrArg (crop v)
  refine congr (congrArg (Row.mk r.base) ?_) ?_
  · funext k
    simp only [bytes]
    rcases fit.2.1 k with e|e <;> rw [e] <;> decide
  · funext k
    exact unpack _ (fit.2.2 k)

theorem same {v : View} {a b : Loc → Nat} (agree : ∀ l, active v l → a l = b l) :
    decode v a = decode v b := by
  cases v with
  | all => rw [show a = b from funext fun l => agree l (.inl rfl)]
  | cached =>
    simp only [decode,crop]
    congr 1
    funext i
    split
    · rename_i h
      exact agree _ (.inr (by simp [bulk,h]))
    · rfl

#assert_proof_axioms recover
#assert_proof_axioms same
#assert_proof_axioms expectedFits
end N9.Handoff.Output
