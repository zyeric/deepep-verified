import DClock
import DLagFuture

/-! Both original traces satisfy the exact clock interface at their
common first finish. Exact streams exist for each trace individually.
No equality of past frames or past choices is assumed. -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open CreditBridge CreditBridge.Lift
open Tapes (firstL)
open Extra.Fifo (once)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Exact (v : Pair.Trace launch) (n : Nat) : Prop where
  cut : Dispatch.Cut v n
  endpoints : Dispatch.Endpoints v
  everyCut : ∀ k, Viability.PairTest .history v (fun _ _ => true) k
  streams : ∃ tr : Dispatch.Streams v, ∀ c d,
    let z := (tr c d).point n
    Completed (v.channel c) c d n z.atCut z.frames
  skipped : ∀ s, EmptyLine (v.channel 0) 0 7 s 0 n

theorem exactAt {v : Pair.Trace launch} {n : Nat}
    (cold : v.state 0 = Pair.initial launch) (fair : v.Fair)
    (cur : AllCurrent v) (done : v.Finished n) : Exact v n := by
  have endpoints : Dispatch.Endpoints v := by
    intro c d i
    exact Lift.latest (v.channel c) d (n := i+1) (congrFun cold c)
      (fun j _ => cur.2.1 c j) i (Nat.lt_succ_self i)
  have cut := Dispatch.atCut cold done
  obtain ⟨tr⟩ := (Dispatch.streams_iff cold fair).mpr endpoints
  have empty : (launch.slice 0).rows 0 7 = 0 := by decide +kernel
  have both : ∀ s : S, 0 < (launch.slice 0).total 0 s := by decide +kernel
  exact ⟨cut,endpoints,(Dispatch.allCuts_iff cold fair).mpr endpoints,
    ⟨tr,Dispatch.clocked cut tr⟩,
    fun s => emptyLine (Native.coldChannel v cold 0) (done.complete 0) empty (both s)⟩

theorem exactPair :
    ∃ n, 32 < n ∧ First early n ∧ First late n ∧ Exact early n ∧ Exact late n ∧
      future early = future late ∧
      (∃ x, Line early 0 0 n firstL x) ∧ (∃ y, Line late 0 0 n firstL y) ∧
      ∀ x y, Line early 0 0 n firstL x → Line late 0 0 n firstL y →
        x.finish = 19 ∧ y.finish = 31 ∧ x ≠ y := by
  obtain ⟨f,g,eq,n,lt,l,r,a,_,b,_,h,_,t,_⟩ := sample
  refine ⟨n,lt,l,r,exactAt rfl f currentOffers.1 l.1,exactAt rfl g currentOffers.2 r.1,
    eq,⟨a,h⟩,⟨b,t⟩,?_⟩
  intro x y hx hy
  have i : x.finish = 19 := once (takenMono _ _ _) hx.path.finish cuts.1
  have j : y.finish = 31 := once (takenMono _ _ _) hy.path.finish cuts.2.2.1
  exact ⟨i,j,fun e => (show 19 ≠ 31 by decide)
    (i.symm.trans ((congrArg Clocks.finish e).trans j))⟩

theorem noExactDecoder :
    ¬ ∃ predict : Nat → Future → Item → Nat,
      ∀ (v : Pair.Trace launch) n e x, v.Fair → AllCurrent v →
        First v n → Exact v n → Line v 0 0 n e x → predict n (future v) e = x.finish := by
  rintro ⟨predict,correct⟩
  obtain ⟨n,_,l,r,a,b,eq,⟨x,h⟩,⟨y,t⟩,diff⟩ := exactPair
  obtain ⟨i,j,_⟩ := diff x y h t
  have p := (correct early n firstL x sample.1 currentOffers.1 l a h).trans i
  have q := (correct late n firstL y sample.2.1 currentOffers.2 r b t).trans j
  rw [eq] at p
  exact (show 19 ≠ 31 by decide) (p.symm.trans q)

#assert_proof_axioms exactAt
#assert_proof_axioms exactPair
#assert_proof_axioms noExactDecoder
#print axioms exactAt
#print axioms exactPair
#print axioms noExactDecoder
end Q1.Progress.Output.DispatchNegative.Lag
