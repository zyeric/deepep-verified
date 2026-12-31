import BAllRows

/-! A one-ticket column is an explicit client of the final drain case.
Head grants are always zero on that column. No edge is invented to pay
for a row that will not be overwritten. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (issued applied)
variable {a : Input} {u : Run a} {d : D} {s : S}

theorem tooShort (cold : u.state 0 = World.initial a) (short : a.total d s ≤ 1) (n : Nat) :
    issued u d s n = 0 ∧ applied u d s n = 0 := by
  obtain ⟨h,i,r,b,g,l,k,t,_⟩ := chain (u.reached n) d 0 s
  have high : issued u d s n ≤ a.total d s := Nat.le_trans i
    (Nat.le_trans r (Nat.le_trans b (Nat.le_trans g (Nat.le_trans l (Nat.le_trans k t)))))
  have low : applied u d s n ≤ issued u d s n := h
  have absent := neverOne u cold d s n
  omega

namespace Drain

def launch : Launch := ⟨fun _ => 2,fun _ => 1,fun _ _ _ => 1,0⟩

theorem nonempty (c d s : D) : (launch.slice c).total d s = 1 ∧
    ((launch.slice c).cfg d 0).routed s 0 = true ∧
    ((launch.slice c).cfg d 1).routed s 0 = false := by decide +revert

theorem actual :
    ∃ v : Pair.Trace launch, v.Fair ∧ Contract v ∧
    (∀ c d s n, issued (v.channel c) d s n = 0 ∧ applied (v.channel c) d s n = 0) ∧
    Eventually (fun n => End v n ∧ ∀ c d s,
      ∃ t j f z p l, Delivered launch c (v.channel c) d s 0 n t j f z p l) := by
  let v := extend launch []
  have sol := contract v rfl (extendFair _ _)
  obtain ⟨k,all⟩ := sol.finish
  refine ⟨v,extendFair _ _,sol,fun c d s => tooShort (coldChannel v rfl c)
    (Nat.le_of_eq (nonempty c d s).1),k,fun n hn => ⟨all n hn,?_⟩⟩
  intro c d s
  exact (all n hn).everyRow sol.cold (by rw [(nonempty c d s).1]; decide)

#assert_proof_axioms tooShort
#assert_proof_axioms nonempty
#assert_proof_axioms actual
end Drain
end Q1.Progress.Native.Joint
