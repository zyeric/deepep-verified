import W2Posting
import W2Bank
import ECReuseWords

/-! A serial logical witness, with disjoint storage and a common time.
Separate owner, modulo-4 slot and unbounded generation. A receive batch
can finish multiple j at the same tick. Its tile uses j to break ties.
The final read is an abstract snapshot, not a host synchronization. -/
namespace W2.Stream
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F Use XWord Q)
open EveningC.SerialCut
set_option maxHeartbeats 1600000
variable {B : Launch} {v : Pair.Trace B}
    (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B) (p : Posting v)

def Issue.word (i : Issue v) (f : F) :=
  EveningC.Reuse.packet (a i.d) i.item.point.channel i.item.source i.item.token f

def Ended.result (e : Ended v) (f : F) :=
  Q.compute ((a e.issue.d).input e.issue.r)
    (fun u => e.issue.word a u.field) (fun w => e.issue.word a (.x w)) f

def buffer (v : Pair.Trace B) : Bank (Issue v × F) (Issue v × F) (Owner × F) where
  addr x := (x.1.owner,x.2)
  gen x := x.1.j
  word x := x.1.word a x.2
  put x := (2*x.1.start,1)
  get x := (2*x.1.start,2)
  target := id
  key x y eq same := Prod.ext (x.1.key y.1 (Prod.mk.inj eq).1 same) (Prod.mk.inj eq).2
  rank x y eq less := .inl (Nat.mul_lt_mul_of_pos_left (x.1.before y.1 (Prod.mk.inj eq).1 less) (by decide))
  ready _ := .inr ⟨rfl,Nat.lt_succ_self 1⟩
  reuse x y eq less := .inl (Nat.mul_lt_mul_of_pos_left (x.1.before y.1 (Prod.mk.inj eq).1 less) (by decide))

def peers (cold : v.state 0 = Pair.initial B) (p : Posting v) :
    Bank (p.Written × F) (Ended v × Use) (Owner × Nat × F) where
  addr x := (x.1.val.owner,x.1.val.j%4,x.2)
  gen x := x.1.val.j
  word x := x.1.val.word a x.2
  put x := (2*p.tick x.1.val,3)
  get x := (2*x.1.last,0)
  target x := (p.done x.1,x.2.field)
  key x y eq same := by
    obtain ⟨own,rest⟩ := Prod.mk.inj eq
    exact Prod.ext (Subtype.ext (x.1.val.key y.1 own same)) (Prod.mk.inj rest).2
  rank x y eq less := by
    obtain ⟨own,rest⟩ := Prod.mk.inj eq
    exact .inl (Nat.mul_lt_mul_of_pos_left
      (p.ordered cold x.1 y.1 own less (Prod.mk.inj rest).1) (by decide))
  ready x := .inl (Nat.mul_lt_mul_of_pos_left (p.prior x.1) (by decide))
  reuse x y eq less := by
    obtain ⟨own,rest⟩ := Prod.mk.inj eq
    have first := x.1.reuse y.1.val own less (Prod.mk.inj rest).1
    exact .inl (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_lt_of_le first (p.lower _ y.1.property)) (by decide))

theorem tileOrder (x y : Ended v) (own : x.issue.owner = y.issue.owner)
    (less : x.issue.j < y.issue.j) {b : Nat} (hi : b ≤ 2) :
    lt (2*x.last,4*x.issue.j+b) (2*y.last,4*y.issue.j+1) := by
  have := x.inOrder y own less
  unfold lt
  omega

def tiles (v : Pair.Trace B) : Bank (Ended v × XWord) (Ended v × XWord) (Owner × XWord) where
  addr x := (x.1.issue.owner,x.2)
  gen x := x.1.issue.j
  word x := x.1.issue.word a (.x x.2)
  put x := (2*x.1.last,4*x.1.issue.j+1)
  get x := (2*x.1.last,4*x.1.issue.j+2)
  target := id
  key x y eq same := Prod.ext (x.1.key y.1 (x.1.issue.key y.1.issue
      (Prod.mk.inj eq).1 same)) (Prod.mk.inj eq).2
  rank x y eq less := tileOrder x.1 y.1 (Prod.mk.inj eq).1 less (Nat.le_succ _)
  ready _ := .inr ⟨rfl,Nat.lt_succ_self _⟩
  reuse x y eq less := tileOrder x.1 y.1 (Prod.mk.inj eq).1 less (Nat.le_refl _)

def outputs (v : Pair.Trace B) :
    Bank (Ended v × F) (Ended v × F) ((D × R × Nat) × F) where
  addr x := (x.1.dest,x.2)
  gen _ := 0
  word x := x.1.result a x.2
  put x := (2*x.1.last,4*x.1.issue.j+3)
  get x := (2*x.1.last,4*x.1.issue.j+4)
  target := id
  key x y eq _ := Prod.ext (x.1.dense y.1 (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  rank _ _ _ less := False.elim (Nat.lt_irrefl _ less)
  ready _ := .inr ⟨rfl,Nat.lt_succ_self _⟩
  reuse _ _ _ less := False.elim (Nat.lt_irrefl _ less)

#assert_proof_axioms buffer
#assert_proof_axioms peers
#assert_proof_axioms tiles
#assert_proof_axioms outputs
end W2.Stream
