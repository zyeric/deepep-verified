import AHExact

/-! Each attempt can contain at most one logged row instruction or
credit application per column. Hence no intermediate report or applied
endpoint can be hidden between two adjacent cuts. -/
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

def cost : Tag → Nat
  | .row .. | .applyCredit .. => 1
  | _ => 0

def weight : List Tag → Nat
  | [] => 0
  | x :: xs => cost x + weight xs

@[simp] theorem weightAppend (a b : List Tag) : weight (a ++ b) = weight a + weight b := by
  induction a with
  | nil => simp [weight]
  | cons x l ih => simp only [List.cons_append,weight,ih,Nat.add_assoc]

@[simp] theorem advances (i : Nat) : weight (List.replicate i .advance) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ,weight,cost,ih]

theorem noTx (u : Run a) (d : D) (s : S) (i : Nat) :
    weight (txTags u d s i) = 0 := by
  cases site : u.site i <;> simp only [txTags,site,pollTags,markTags,weightAppend]
  all_goals first | rfl | split <;> rfl

theorem noScan (s : S) (b : Scanner) (p : Ports) (o : ScanRead) :
    weight (scanTags s b p o) = 0 := by
  simp only [scanTags]
  split
  · rfl
  split
  · cases b.flags with
    | none => rfl
    | some f => dsimp only; split <;> rfl
  · rfl

theorem noPeer (a : Input) (d : D) (x : World) (k : Site) (v : Values) :
    weight (ownerTags a d x k v) ≤ 1 := by
  rcases selectRow a d x k v with ⟨_,off⟩ | ⟨r,_,_,eq⟩
  · rw [off]; exact Nat.zero_le _
  rw [eq]
  unfold peerTags
  split
  · exact Nat.le_refl _
  split <;> exact Nat.zero_le _

theorem wireBound (l m : Wire) :
    weight (wireTags l m) = if l.applied < m.applied then 1 else 0 := by
  simp only [wireTags,weightAppend,advances,Nat.zero_add]
  split <;> split <;> rfl

theorem one (u : Run a) (d : D) (s : S) (i : Nat) :
    weight (expected u d s i) ≤ 1 := by
  have skip : weight (if u.site i = .scan d then scanTags s (board u d i) ((u.state i).ports d)
      (scanRead (u.values i) d) else []) = 0 := by
    split
    · exact noScan _ _ _ _
    · rfl
  simp only [expected,controls,weightAppend,noTx,skip,wireBound,Nat.zero_add,Nat.add_zero]
  rcases selectRow a d (u.state i) (u.site i) (u.values i) with ⟨_,off⟩ | ⟨r,_,wire,_⟩
  · rw [off]; split <;> decide
  have noPay : ((u.state (i+1)).wire d s).applied = ((u.state i).wire d s).applied := by
    rw [u.next]
    simp only [World.advance,Wire.applied_credit,wire,Wire.attempt]
  simp only [noPay,Nat.lt_irrefl,↓reduceIte,Nat.zero_add]
  exact noPeer _ _ _ _ _

#assert_proof_axioms one
end Q1.Progress.CreditBridge.Lift
