import CommVerify.ProofAudit

/-! One channel, one sender and one remote domain. All ordinal counters
are local to this slice. The two sparse tables have different row spaces. -/
namespace NormalCombine

def stop : Nat := 33554432

/-- Non-cached dispatch's ordinal or -1, before any reverse scan. -/
def table : Nat → List Bool → List Int
  | _, [] => []
  | q, true :: xs => (q : Int) :: table (q+1) xs
  | q, false :: xs => -1 :: table q xs

/-- Right-to-left traversal. The state carries across NVL TMA batches,
but is reset at each domain/channel boundary. -/
def scan (carry : Nat) : List Int → Nat × List Int
  | [] => (carry, [])
  | x :: xs =>
    let (last, out) := scan carry xs
    if x < 0 then (last, (-((last : Int))-1) :: out)
    else (x.toNat, x :: out)

def notify (xs : List Int) : List Int := (scan stop xs).2

theorem scan_append (carry : Nat) (a b : List Int) :
    scan carry (a ++ b) =
      ((scan (scan carry b).1 a).1, (scan (scan carry b).1 a).2 ++ (scan carry b).2) := by
  induction a with
  | nil => simp [scan]
  | cons h t ih => simp only [List.cons_append,scan,ih]; split <;> simp

theorem scan_length (carry : Nat) (a : List Int) : (scan carry a).2.length = a.length := by
  induction a with
  | nil => rfl
  | cons h t ih => simp only [scan]; split <;> simp [ih]

theorem again (carry : Nat) (a : List Int) :
    scan carry (scan carry a).2 = scan carry a := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    simp only [scan]
    by_cases neg : h < 0
    · simp only [neg, ite_true, scan, ih]
      rw [ite_eq_left (by omega)]
    · simp [neg,scan,ih]

def count (bits : List Bool) := (bits.filter id).length

@[simp] theorem table_length (q : Nat) (bits : List Bool) : (table q bits).length = bits.length := by
  induction bits generalizing q with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [table,ih]

theorem table_append (q : Nat) (a b : List Bool) :
    table q (a ++ b) = table q a ++ table (q + count a) b := by
  induction a generalizing q with
  | nil => simp [table,count]
  | cons x xs ih =>
    cases x <;> simp [table,ih,count,Nat.add_comm,Nat.add_left_comm]

theorem carry_eq (q : Nat) (xs : List Bool) :
    (scan stop (table q xs)).1 = if count xs = 0 then stop else q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false =>
      change (scan stop (table q xs)).1 = _
      exact ih
    | true =>
      have nz : count (true :: xs) ≠ 0 := by simp [count]
      rw [ite_eq_right nz]
      simp [table,scan,show ¬ ((q : Int) < 0) from by omega]

def mark (q : Nat) (hit : Bool) (later : List Bool) : Int :=
  if hit then (q : Int) else -(((if count later = 0 then stop else q) : Nat))-1

theorem cell (a b : List Bool) (x : Bool) :
    (notify (table 0 (a ++ x :: b)))[a.length]? = some (mark (count a) x b) := by
  unfold notify
  rw [table_append,Nat.zero_add,scan_append]
  simp only
  rw [List.getElem?_append_right (by simp only [scan_length,table_length,Nat.le_refl])]
  rw [scan_length,table_length,Nat.sub_self]
  cases x <;> simp [table,scan,mark,carry_eq,show ¬ ((count a : Int) < 0) from by omega]

def select (heads : List Int) (index : Nat) : Option Nat := do
  let h ← heads[index]?
  if h < 0 then none else some h.toNat

theorem lookup (a b : List Bool) (x : Bool) :
    select (notify (table 0 (a ++ x :: b))) a.length = if x then some (count a) else none := by
  unfold select
  rw [cell]
  cases x <;> simp [mark] <;> omega

def present (m : Nat) : Bool := m != 0
def peerBit (peer m : Nat) : Bool := m.testBit peer

def rdma (masks : List Nat) := table 0 (masks.map present)
def nvl (masks : List Nat) (peer : Nat) :=
  table 0 ((masks.filter present).map (peerBit peer))

def reverseRow (masks : List Nat) (peer base t : Nat) : Option Nat := do
  let i ← select (notify (rdma masks)) t
  let j ← select (notify (nvl masks peer)) i
  return base + j

theorem count_map (f : Nat → Bool) (xs : List Nat) : count (xs.map f) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [count,List.map_cons,List.filter_cons,id] at *
    split <;> simp [ih]

theorem compact (peer : Nat) (xs : List Nat) :
    (xs.filter present).filter (peerBit peer) = xs.filter (fun v => v.testBit peer) := by
  rw [List.filter_filter]
  congr 1
  funext m
  by_cases z : m = 0
  · simp [z,present,peerBit]
  · simp [z,present,peerBit]

theorem reverseRow_eq (pre post : List Nat) (m peer base : Nat) :
    reverseRow (pre ++ m :: post) peer base pre.length =
      if m.testBit peer then some (base + (pre.filter (fun v => v.testBit peer)).length) else none := by
  unfold reverseRow rdma
  rw [List.map_append,List.map_cons,← List.length_map (f:=present) (as:=pre),lookup,count_map]
  by_cases z : m = 0
  · simp [z,present]
  · have h : present m = true := by simp [present,z]
    simp only [h,ite_true,bind,pure,Option.bind,nvl,List.filter_append,List.filter_cons,
      List.map_append,List.map_cons]
    rw [← List.length_map (f:=peerBit peer) (as:=pre.filter present),lookup,count_map,compact]
    cases v : m.testBit peer <;> simp [peerBit,v]

#assert_proof_axioms scan_append
#assert_proof_axioms again
#assert_proof_axioms cell
#assert_proof_axioms reverseRow_eq

end NormalCombine
