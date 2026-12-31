import BVerified

/-! The endpoint condition is local to past credit requests. It does
not require deciding visibility or predicting which services a future
scheduler will supply. Failure is irreversible on a retained tape. -/
namespace Q1.Progress.Native.Joint
variable {a : Input} {u v : Run a} {n : Nat}

theorem CommonPast.backing (h : CommonPast u v n) (ok : Backed u n) : Backed v n := by
  intro i lt d s t read
  rw [← h.states i (Nat.le_of_lt lt),← h.offers i lt] at read ⊢
  obtain ⟨p,le,seen⟩ := ok i lt d s t read
  refine ⟨p,le,?_⟩
  rw [Extra.Fifo.applied,← h.states p (by omega)]
  exact seen

namespace Endpoint
variable {B : Launch} {x y : Pair.Trace B} {p : List Choice} {z : Pair.State}

def Accepts (x : Pair.Trace B) (n : Nat) := ∀ c, Backed (x.channel c) n

def Extendible (B : Launch) (p : List Choice) (z : Pair.State) :=
  ∃ w m, Potential.Costed B p z w m ∧ ∀ j, Accepts w j

theorem past (e : Accepts x n) {i : Nat} (le : i ≤ n) : Accepts x i :=
  fun c j lt => e c j (Nat.lt_of_lt_of_le lt le)

theorem invariant (a : Realizes x p) (b : Realizes y p) :
    Accepts x p.length ↔ Accepts y p.length :=
  ⟨fun ok c => (a.coincide b c).backing (ok c),
    fun ok c => (b.coincide a c).backing (ok c)⟩

theorem feasible (start : x.state 0 = Pair.initial B) (n : Nat) :
    Extendible B (tape x.offer n) (x.state n) ↔ Accepts x n := by
  constructor
  · rintro ⟨w,m,h,all⟩
    have real : Realizes w (tape x.offer n) :=
      ⟨h.execution.properties.cold,h.execution.same⟩
    have valid := (invariant real (atPrefix x start n).2).mp (all _)
    rwa [tape_length] at valid
  · intro ok
    obtain ⟨m,h⟩ := Potential.costed (continuation (allChannels x start n))
    exact ⟨_,m,h,fun j c => (remainsBacked x start n ok).2 c j⟩

theorem replay (ran : Global B p z) : Extendible B p z ↔
    ∀ v : Pair.Trace B, Realizes v p → Accepts v p.length := by
  constructor
  · rintro ⟨w,m,e,h⟩ v real
    exact (invariant ⟨e.execution.properties.cold,e.execution.same⟩ real).mp (h _)
  · intro ok
    have e := continuation ran
    have m : Realizes (extend B p) p := ⟨e.properties.cold,e.same⟩
    have h := (feasible m.init p.length).mpr (ok _ m)
    rwa [m.keeps,e.anchor] at h

theorem actual (B : Launch) (t : Nat) : Accepts (Execute.actual B) t := by
  intro c
  apply backedFresh
  intro i _ l
  change (((Execute.actual B).offer i).atChannel c).sample l = none
  unfold Choice.atChannel
  split <;> rfl

#assert_proof_axioms past
#assert_proof_axioms invariant
#assert_proof_axioms feasible
#assert_proof_axioms replay
#assert_proof_axioms actual
end Endpoint
#assert_proof_axioms CommonPast.backing
end Q1.Progress.Native.Joint
