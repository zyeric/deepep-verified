import NWLog
import EVWordActual

/-! The earliest positive release on the same word that has not yet
arrived at a load, restricted to strict versions before that attempt.
The definition does not inspect either execution's RF or RV. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
open CommVerify.EventGraph (Execution Consistent Program)
open Q1.Progress.Evening (AtRead Backed Birth monotone)
open Pulse (Node Reads Writes clock key number live source)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {B : Launch} {v : Pair.Trace B} {X : Execution Node Nat}
    {c : D} {w : Word} {l : L} {n i j t : Nat} {a b r : Node}

def Pending (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) (r a : Node) :=
  Writes v n a ∧ key a = key r ∧ 0 < clock a ∧ clock a < clock r ∧ ¬ X.cause a r

def Border (v : Pair.Trace B) (n : Nat) (X : Execution Node Nat) (r a : Node) :=
  Pending v n X r a ∧ ∀ b, Pending v n X r b → clock a ≤ clock b

theorem earliest (p : Pending v n X r b) :
    ∃ a, Border v n X r a ∧ clock a ≤ clock b := by
  suffices go : ∀ d, ∀ x, clock x = d → Pending v n X r x →
      ∃ a, Border v n X r a ∧ clock a ≤ d from go _ b rfl p
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x eq hit
    by_cases short : ∃ y, Pending v n X r y ∧ clock y < d
    · obtain ⟨y,h0,lt⟩ := short
      obtain ⟨w,first,le⟩ := ih _ lt y rfl h0
      exact ⟨w,first,Nat.le_trans le (Nat.le_of_lt lt)⟩
    exact ⟨x,⟨hit,fun y e => Nat.le_trans (Nat.le_of_eq eq)
      (Nat.le_of_not_gt (fun lt => short ⟨y,e,lt⟩))⟩,Nat.le_of_eq eq⟩

theorem oneBorder (ha : Border v n X r a) (hb : Border v n X r b) : a = b :=
  Pulse.writerKey ha.1.1 hb.1.1 (ha.1.2.1.trans hb.1.2.1.symm)
    (Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1))

theorem missing_iff (log : Tape v n X) (rd : Reads v n r) :
    (∃ a, Border v n X r a) ↔ number v r ≠ Pulse.preValue v r := by
  rw [Pulse.delayed_iff log.history rd]
  constructor
  · rintro ⟨a,⟨wr,loc,pos,lt,miss⟩,_⟩
    exact ⟨a,wr,loc,Nat.lt_of_not_ge (fun le => miss ((log.positive wr rd loc pos).mpr le)),lt⟩
  rintro ⟨a,wr,loc,later,lt⟩
  have miss : ¬ X.cause a r :=
    fun e => Nat.not_lt_of_ge ((log.anchor rd).2.2.2.2 _ wr loc e) later
  obtain ⟨b,first,_⟩ := earliest (v := v) (n := n) (X := X) (r := r) (b := a)
    ⟨wr,loc,Nat.lt_of_le_of_lt (Nat.zero_le _) later,lt,miss⟩
  exact ⟨b,first⟩

theorem along {S0 : Node → Node → Prop}
    (next0 : ∀ x y, Adjacent v n x y → S0 x y)
    (trans0 : ∀ x y z, S0 x y → S0 y z → S0 x z)
    (aa : Writes v n a) (bb : Writes v n b) (same : key a = key b)
    (pos : 0 < clock a) (lt : clock a < clock b) : S0 a b := by
  suffices go : ∀ d : Nat, ∀ x y, Writes v n x → Writes v n y → key x = key y →
      0 < clock x → clock x < clock y → clock y - clock x = d → S0 x y
    from go _ _ _ aa bb same pos lt rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y wx wy addr positive step dist
    by_cases has : ∃ m, Writes v n m ∧ key x = key m ∧ clock x < clock m ∧ clock m < clock y
    · obtain ⟨m,wm,tag,lo,hi⟩ := has
      exact trans0 x m y
        (ih (clock m - clock x) (by omega) x m wx wm tag positive lo rfl)
        (ih (clock y - clock m) (by omega) m y wm wy (tag.symm.trans addr)
          (Nat.lt_trans positive lo) hi rfl)
    exact next0 _ _ ⟨wx,wy,addr,positive,step,has⟩

#assert_proof_axioms earliest
#assert_proof_axioms oneBorder
#assert_proof_axioms missing_iff
#assert_proof_axioms along
#print axioms missing_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll
