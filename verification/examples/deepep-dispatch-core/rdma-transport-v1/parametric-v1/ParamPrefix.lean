import ParamWitness
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal
open CommVerify.EventGraph

namespace Q
structure Prefix where
  rankBase : D → Nat
  start : D → Int
  finish : D → Int

namespace Prefix
variable (p : Prefix)

def decode (x : Int) := (-1-x).toNat
def seed (s : D) := p.rankBase s + decode (p.start s)
def width (s : D) := (p.start s - p.finish s).toNat
def well (s : D) := -(2^31 : Int) ≤ p.finish s ∧ p.finish s ≤ p.start s ∧ p.start s < 0
instance (s : D) : Decidable (p.well s) := by unfold well;infer_instance
def matchesQ (q : Q) := ∀ s, p.well s ∧ p.seed s = q.base s ∧
    decode (p.finish s) = decode (p.start s) + (q.targets s).length
instance (q : Q) : Decidable (p.matchesQ q) := by unfold matchesQ;infer_instance

def mix (x : Nat → Nat) (step : Nat) (l : Nat) := x l + x (l ^^^ step)
def init (l : Nat) := if l = 0 then p.width 0 else if l = 1 then p.width 1 else 0
def r0 := mix (mix (mix (mix (mix p.init 16) 8) 4) 2) 1

private theorem half (k : Nat) (sz : k = 16 ∨ k = 8 ∨ k = 4 ∨ k = 2) (l : Lane) :
    ((l.val%(2*k) < k ∧ (l.val ^^^ k)%(2*k) = l.val%(2*k)+k) ∨
    (k ≤ l.val%(2*k) ∧ (l.val ^^^ k)%(2*k)+k = l.val%(2*k))) ∧
    (l.val ^^^ k) < 32 ∧ l.val % k = (l.val%(2*k)) % k := by
  revert l
  rcases sz with h|h|h|h <;> subst k <;> decide +kernel

private theorem stage (x : Nat → Nat) (k : Nat) (sz : k = 16 ∨ k = 8 ∨ k = 4 ∨ k = 2)
    (hx : ∀ l : Lane, x l.val = p.init (l.val%(2*k))) (l : Lane) :
    mix x k l.val = p.init (l.val%k) := by
  obtain ⟨eq,lt,r⟩ := half k sz l
  have bound := Nat.mod_lt l.val (show 0 < 2*k by omega)
  have other := hx ⟨_,lt⟩
  simp only at other
  rw [mix,hx l,other,r]
  rcases eq with ⟨a,b⟩|⟨a,b⟩
  · rw [Nat.mod_eq_of_lt a,b]
    have : p.init (l.val%(2*k)+k) = 0 := by unfold init;split <;> first | split <;> omega | omega
    rw [this,Nat.add_zero]
  · rw [Nat.mod_eq_sub_mod a,Nat.mod_eq_of_lt (show l.val%(2*k)-k < k by omega),show l.val%(2*k)-k=(l.val ^^^ k)%(2*k) by omega]
    have : p.init (l.val%(2*k)) = 0 := by unfold init;split <;> first | split <;> omega | omega
    rw [this,Nat.zero_add]

theorem reduction (l : Lane) : p.r0 l.val = p.width 0 + p.width 1 := by
  have a := p.stage p.init 16 (by decide) (fun i => by rw [Nat.mod_eq_of_lt (show i.val < 2*16 from i.isLt)])
  have b := p.stage _ 8 (by decide) a
  have c := p.stage _ 4 (by decide) b
  have e := p.stage _ 2 (by decide) c
  have flip : ∀ i : Lane, (i.val ^^^ 1) < 32 ∧
      (i.val%2=0 ∧ (i.val ^^^ 1)%2=1 ∨ i.val%2=1 ∧ (i.val ^^^ 1)%2=0) := by decide +kernel
  have y := e ⟨_,(flip l).1⟩
  simp only at y
  unfold r0
  rw [mix,e l,y]
  rcases (flip l).2 with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> first | rfl | exact Nat.add_comm _ _

theorem amount {q : Q} (hp : p.matchesQ q) (s : D) :
    p.width s = (q.targets s).length := by
  obtain ⟨⟨_,a,b⟩,_,hi⟩ := hp s
  unfold decode at hi
  unfold width
  omega

theorem remaining {q : Q} (hp : p.matchesQ q) (h : q.Valid) (l : Lane) :
    p.r0 l.val = q.n := by rw [p.reduction,p.amount hp,p.amount hp,h.route.size]

end Prefix

variable {q : Q} {h : q.Valid} {d : Input} {v : Values q} {e : q.Ex}

def own (e : q.Ex) (l : Lane) (i : Nat) :=
  if hi : i < q.n then e.readValue (.load ⟨i,hi⟩ (.domain l)) else 0

def r26 (e : q.Ex) (p : Prefix) (l : Lane) (i : Nat) :=
  (if hl : l.val < 2 then p.seed ⟨l.val,hl⟩ else 0) + count (own e l) l.val i

def scatter (e : q.Ex) (p : Prefix) (j : q.I) (l : Lane) :=
  r26 e p ⟨own e l j % 32,by omega⟩ j

namespace Run
variable (r : Run d h v e)
include r

theorem lane (j : q.I) (l : Lane) : own e l j = q.toRoute.domain j := by
  rw [own,dite_eq_left j.isLt];exact r.current j (.domain l)

theorem privateCount (l : Lane) (i : Nat) (hi : i ≤ q.n) :
    count (own e l) l.val i = count q.toRoute.domain l.val i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count,count,ih (by omega),show own e l i = q.toRoute.domain i from r.lane ⟨i,hi⟩ l]

theorem shuffle {p : Prefix} (hp : p.matchesQ q) (j : q.I) (l : Lane) :
    scatter e p j l = q.toRoute.row j := by
  unfold scatter r26
  rw [r.privateCount _ _ (by omega)]
  simp only [r.lane,Route.domain,Nat.mod_eq_of_lt (show (q.src j).val < 32 by omega),
    dite_eq_left (q.src j).isLt,(hp (q.src j)).2.1]
  rfl
end Run
#assert_proof_axioms Prefix.remaining
#assert_proof_axioms Run.shuffle
end Q
end CommVerify.DeepEP.Normal
