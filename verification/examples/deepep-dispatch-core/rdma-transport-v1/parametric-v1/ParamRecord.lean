import ParamLoop
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q
def stamp (q : Q) (j : q.I) : List Nat :=
  [j.val,q.batch j,q.toRoute.domain j,q.toRoute.token j,q.toRoute.ordinal j,q.toRoute.row j,
    j.val+1,r69 j,r70 j,q.n-(j.val+1),q.refund j]

structure Record where
  q : Q
  p : Prefix
  rows : List (List Nat)

def Record.check (b : Record) :=
  let r := b.q.toRoute
  ((∀ s : D, count r.domain s r.n = (r.targets s).length) ∧
   (∀ s : D, (r.targets s).Pairwise (· < ·)) ∧
    r.base 0 + (r.targets 0).length ≤ r.base 1) ∧
  0 < b.q.capacity ∧ (∀ j, b.q.bounds j) ∧ b.q.tails.Pairwise (· ≤ ·) ∧
  (∀ k : b.q.Scan, b.q.top k ≤ b.q.n) ∧ b.p.matchesQ b.q ∧
  b.rows.length = b.q.n ∧ ∀ j : b.q.I, b.rows[j.val]? = some (stamp b.q j)

instance (b : Record) : Decidable b.check := by unfold Record.check;dsimp only;infer_instance

theorem Record.valid {b : Record} (ok : b.check) : b.q.Valid := by
  obtain ⟨⟨a,d,c⟩,e,f,g,i,_⟩ := ok
  exact ⟨⟨a,d,c⟩,e,f,g,i⟩

theorem Record.prefixOK {b : Record} (ok : b.check) : b.p.matchesQ b.q :=
  ok.2.2.2.2.2.1

def pair {α : Type} (a b : α) (s : D) := if s.val=0 then a else b
def make (n cap : Nat) (t : D → List Nat) (base : D → Nat) (p : Prefix)
    (s : List D) (stop tails : List Nat) (rows : List (List Nat)) : Record :=
  ⟨⟨⟨n,t,base,fun i => s[i]?.getD 0⟩,cap,fun i => stop[i]?.getD 0,tails⟩,p,rows⟩

#assert_proof_axioms Record.valid
end Q
end CommVerify.DeepEP.Normal
