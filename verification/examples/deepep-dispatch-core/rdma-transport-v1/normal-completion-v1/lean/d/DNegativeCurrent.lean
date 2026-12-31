import DNegativeFresh
import DClock

/-! Immediate credits. Both native histories pass the exact checks at
the same completed cut. The full item table still omits the first finish.
No equality of Worlds, past Choices or exact frames is asserted. -/
namespace Q1.Progress.Output.DispatchNegative.Now
open CreditBridge CreditBridge.Lift
open Tapes (twin left firstL lastL)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Exact (v : Pair.Trace twin) (n : Nat) : Prop where
  fair : v.Fair
  fresh : Fresh v
  current : Latest v
  cut : Dispatch.Cut v n
  endpoints : Dispatch.Endpoints v
  everyCut : ∀ k, Viability.PairTest .history v (fun _ _ => true) k
  streams : ∃ tr : Dispatch.Streams v, ∀ c d,
    let z := (tr c d).point n
    Completed (v.channel c) c d n z.atCut z.frames
  empty : EmptyCustomer v n

theorem exactAt {v : Pair.Trace twin} {n : Nat}
    (cold : v.state 0 = Pair.initial twin) (fair : v.Fair)
    (raw : Fresh v) (finish : v.Finished n) : Exact v n := by
  have cur := latestOfFresh raw
  have endpoints : Dispatch.Endpoints v := by
    intro c d i
    exact Lift.latest (v.channel c) d (n := i+1) (congrFun cold c)
      (fun j _ => cur.1 c j) i (Nat.lt_succ_self i)
  have cut := Dispatch.atCut cold finish
  obtain ⟨tr⟩ := (Dispatch.streams_iff cold fair).mpr endpoints
  exact ⟨fair,raw,cur,cut,endpoints,(Dispatch.allCuts_iff cold fair).mpr endpoints,
    ⟨tr,Dispatch.clocked cut tr⟩,emptyCustomer cold finish⟩

theorem exactPair :
    ∃ n, 32 ≤ n ∧ Exact left n ∧ Exact together n ∧ table left n = table together n ∧
      Timed left n firstL 17 18 ∧ Timed together n firstL 17 30 ∧
      Timed left n lastL 29 30 ∧ Timed together n lastL 29 30 ∧
      ¬ ∃ x, Line left 0 0 n firstL x ∧ Line together 0 0 n firstL x := by
  obtain ⟨lf,rf,n,le,l,r,eq,x,y,p,q,_⟩ := common
  exact ⟨n,le,exactAt rfl lf freshOffers.1 l,exactAt rfl rf freshOffers.2 r,
    eq,x,y,p,q,noSharedLine n n⟩

theorem noExactDecoder :
    ¬ ∃ predict : Nat → (D → R → Point → Option Item) → Item → Nat,
      ∀ (v : Pair.Trace twin) n e x, Exact v n → Line v 0 0 n e x →
        predict n (table v n) e = x.finish := by
  rintro ⟨predict,correct⟩
  obtain ⟨n,_,l,r,eq,⟨x,h,_,_,_,a⟩,⟨y,k,_,_,_,b⟩,_⟩ := exactPair
  have i := (correct left n firstL x l h).trans a
  have j := (correct together n firstL y r k).trans b
  rw [eq] at i
  exact (show 19 ≠ 31 by decide) (i.symm.trans j)

#assert_proof_axioms exactAt
#assert_proof_axioms exactPair
#assert_proof_axioms noExactDecoder
#print axioms exactAt
#print axioms exactPair
#print axioms noExactDecoder
end Q1.Progress.Output.DispatchNegative.Now
