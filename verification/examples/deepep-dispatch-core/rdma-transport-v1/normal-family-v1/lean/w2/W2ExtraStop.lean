import W2PlusExample
import W2PlusHosts
import LWDetected

/-! The W1 supplement's successful online result identifies exactly the
first full cut of one fixed calendar. Preserve W1's chosen model witness
separately. Its stronger SameGraph contract is not asserted about the
sparse construction. -/
namespace Q1.Progress.Output.Dispatch.W2.Full
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Q1.Progress.Evening (Provider)
set_option maxRecDepth 49152
set_option maxHeartbeats 7200000

variable {B : Launch} {v : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider v n} {done : v.Finished n}

structure FirstAt (control : Late.ControlAt v m n) (q : Supplied u fit h done) : Prop where
  track : Late.Timeline control q
  window : AllCuts q
  host : ∀ k, ((∀ i, prefixAt q k i) ↔ m ≤ k) ∧
    (∀ d r j f, prefixAt q k (q.observers.host d r j f) ↔ m ≤ k)
  carry : ∀ k, ∀ p : Provider v k, ∀ stop : v.Finished k, Late.Preserved q p stop

theorem atFirst (control : Late.ControlAt v m n) (h : Provider v n) (endN : v.Finished n)
    (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d) :
    FirstAt control (fixedGraph u fit h endN) := by
  have cal := (all u fit h endN).2.2.2.1
  refine ⟨Late.timeline control _,cal,?_,fun _ _ _ => Late.preserved _ _ _⟩
  intro k
  obtain ⟨eq,readers⟩ := hostGate fit h endN (Canon.cells u h.cold n) k
  exact ⟨eq.trans (control.exactCuts k).symm,
    fun d r j f => (readers d r j f).trans (control.exactCuts k).symm⟩

def Received (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (v : Pair.Trace B) (m : Nat) :=
  ∃ n, ∃ cut : Cut v n, ∃ h : Provider v n, ∃ a : Source v n u,
    ∃ q : Supplied u fit h cut.done, ∃ control : Late.ControlAt v m n,
      Late.ModelAt u fit h cut.done a q ∧ Late.Timeline control q ∧
      let z := fixedGraph u fit h cut.done
      q.Agree z ∧ FirstAt control z ∧ Complete z ∧
      (∀ l, ∀ p : Provider v l, ∀ stop : v.Finished l,
        q.Agree (reindex z p stop) ∧ Late.Preserved z p stop)

theorem detected (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (cold : v.state 0 = Pair.initial B) (fuel i : Nat) :
    Late.Online.packed v fuel = (i,.accepted) ↔ i ≤ fuel ∧ Received u fit v i := by
  rw [Late.detected u fit cold fuel i]
  constructor
  · rintro ⟨le,n,cut,h,a,q,control,old,track⟩
    let z := fixedGraph u fit h cut.done
    have first := atFirst control h cut.done u fit
    exact ⟨le,n,cut,h,a,q,control,old,track,q.agree z,first,(all u fit h cut.done).1,
      fun l p stop => ⟨q.agree _,first.carry l p stop⟩⟩
  rintro ⟨le,n,cut,h,a,q,control,old,track,_⟩
  exact ⟨le,n,cut,h,a,q,control,old,track⟩

#assert_proof_axioms atFirst
#assert_proof_axioms detected
#print axioms detected
end Q1.Progress.Output.Dispatch.W2.Full
