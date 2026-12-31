import BFirstEnd
import BSerial

/-! Locate the first satisfying state using the same Run offers, including
all idle and retry slots. The evaluator's eager arrays are purely a
representation of the original World.advance (Evaluate.advance_eq). -/
namespace Q1.Progress.Native.Joint.Locate
open Evaluate (Probe)

def step (a : Input) (x : World) (o : Attempt) :=
  Evaluate.advance a x o.site (x.values a o)

theorem step_eq {a : Input} (u : Run a) (i) :
    step a (u.state i) (u.offer i) = u.state (i+1) := by
  rw [u.next]
  exact Evaluate.advance_eq ((u.sound i).step _ _).sound

def search (a : Input) (pred : World → Bool) (offer : Nat → Attempt) (p : Probe) : Nat → Probe
  | 0 => p
  | n+1 => if pred p.world then p else
    search a pred offer ⟨p.attempts+1,step a p.world (offer p.attempts)⟩ n

structure Located {a : Input} (u : Run a) (pred : World → Bool) (fuel : Nat) (p : Probe) : Prop where
  le : p.attempts ≤ fuel
  pos : p.world = u.state p.attempts
  earlier : ∀ i, i < p.attempts → pred (u.state i) = false
  earlyStop : p.attempts < fuel → pred p.world = true

theorem faithful {a : Input} (u : Run a) (pred : World → Bool) (cap : Nat) (p : Probe)
    (eq : p.world = u.state p.attempts) (before : ∀ i, i < p.attempts → pred (u.state i) = false) :
    Located u pred (p.attempts+cap) (search a pred u.offer p cap) := by
  induction cap generalizing p with
  | zero => exact ⟨Nat.le_refl _,eq,before,fun lt => (Nat.lt_irrefl _ lt).elim⟩
  | succ n ih =>
    simp only [search]
    split
    · rename_i yes
      exact ⟨Nat.le_add_right _ _,eq,before,fun _ => yes⟩
    · rename_i no
      rw [show p.attempts + (n+1) = (p.attempts+1)+n by omega]
      refine ih ⟨p.attempts+1,step a p.world (u.offer p.attempts)⟩ ?_ ?_
      · dsimp only
        rw [eq,step_eq]
      · intro i lt
        change i < p.attempts+1 at lt
        by_cases cut : i = p.attempts
        · rw [cut,← eq]; exact Bool.eq_false_iff.mpr no
        · exact before _ (by omega)

theorem locate {a : Input} (u : Run a) (pred : World → Bool) (cap : Nat) :
    Located u pred cap (search a pred u.offer ⟨0,u.state 0⟩ cap) := by
  simpa only [Nat.zero_add] using faithful u pred cap ⟨0,_⟩ rfl (by intro i hi; exact (Nat.not_lt_zero _ hi).elim)

open Trial (launch Defect)
def paid (s : S) (x : World) := decide (0 < x.heads s 0)

def offers (order : List (D × Site)) (c : D) (i : Nat) :=
  let k := cycle order (0,.idle) i
  (Choice.mk k.1 (fresh k.2)).atChannel c

def find (c : D) (s : S) (fuel : Nat) :=
  let a := launch.slice c
  search a (paid s) (offers (Pair.order launch) c) ⟨0,World.initial a⟩ fuel

abbrev baseline (c : D) := (extend launch []).channel c

theorem found (c : D) (s : S) (fuel : Nat) :
    Located (baseline c) (paid s) fuel (find c s fuel) :=
  locate (baseline c) _ fuel

variable {v w : Pair.Trace launch} {c : D} {s : S} {i fuel : Nat}

theorem belongs (h : Defect c s v i) (j) (early : j ≤ i+1) :
    (baseline c).state j = v.state j c := by
  have matchTape : tape (extend launch []).offer (i+1) = tape v.offer (i+1) :=
    List.map_congr_left fun k member =>
      (h.ordinary k (Nat.ne_of_lt (List.mem_range.mp member))).symm
  exact congrFun (agrees rfl h.cold matchTape j early).2 _

theorem first (h : Defect c s v i) (positive : paid s (find c s fuel).world = true) :
    (find c s fuel).attempts = i+1 ∧ (find c s fuel).world = v.state (i+1) c := by
  let p := find c s fuel
  have probe := found c s fuel
  have yes : paid s ((baseline c).state p.attempts) = true := probe.pos ▸ positive
  have lo : i < p.attempts := by
    apply Nat.lt_of_not_ge
    intro le
    rw [belongs h _ (by omega)] at yes
    have off : (v.state p.attempts c).heads s 0 = 0 := (h.firstPayment.small _ le).unpaid
    simp [paid,off] at yes
  have hi : p.attempts ≤ i+1 := by
    apply Nat.le_of_not_gt
    intro lt
    have empty := probe.earlier _ lt
    rw [belongs h _ (Nat.le_refl _)] at empty
    have pos : 2 ≤ (v.state (i+1) c).heads s 0 := h.firstPayment.threshold
    simp only [paid,decide_eq_false_iff_not] at empty
    omega
  have eq : p.attempts = i+1 := Nat.le_antisymm hi lo
  exact ⟨eq,probe.pos.trans ((congrArg (baseline c).state eq).trans (belongs h _ (Nat.le_refl _)))⟩

#assert_proof_axioms step_eq
#assert_proof_axioms faithful
#assert_proof_axioms locate
#assert_proof_axioms found
#assert_proof_axioms belongs
#assert_proof_axioms first
end Q1.Progress.Native.Joint.Locate
