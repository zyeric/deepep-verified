import DLagRejoin
import DLagRows

/-! This decoder receives the first completion index and everything from
cut 32 onward, including future choices and every consumed-item table.
The earlier receive boundary still cannot be reconstructed. -/
namespace Q1.Progress.Output.DispatchNegative.Lag
open Tapes (firstL lastL)
open Extra.Fifo (once)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev Future := Nat → Pair.State × Choice × (D → R → Point → Option Item)
def future (v : Pair.Trace launch) : Future :=
  fun j => (v.state (32+j),v.offer (32+j),fun d r => recover v d r (32+j))

theorem sameFuture : future early = future late := by
  funext j
  have le := Nat.le_add_right 32 j
  refine Prod.ext (onward _ le) (Prod.ext (choices (32+j) (by omega) (by omega)) ?_)
  funext d r p
  change recover early d r (32+j) p = recover late d r (32+j) p
  have same (e : Item) :
      recover early d r (32+j) p = some e ↔ recover late d r (32+j) p = some e := by
    rw [recover_iff (v := early) rfl,recover_iff (v := late) rfl,allRows le]
  cases h : recover early d r (32+j) p with
  | some e => exact ((same e).mp h).symm
  | none =>
    cases k : recover late d r (32+j) p with
    | none => rfl
    | some e => exact h.symm.trans ((same e).mpr k)

variable {B : Launch} {v w : Pair.Trace B} {n : Nat}

/-- Transfer only the termination predicate. The other trace's replay
and accounts are built using its own steps. -/
theorem transferFinish (cold : w.state 0 = Pair.initial B)
    (eq : v.state n = w.state n) (h : v.Finished n) : w.Finished n := by
  have done : Done w n := by
    intro c
    change Complete (B.slice c) ((w.state n c).cut (B.slice c))
    rw [← eq]
    exact h.complete c
  refine ⟨h.nonempty,Native.allChannels w cold n,done,
    fun c d r => (w.channel c).account (congrFun cold c) d r ((done c).retired d r),?_,?_,?_,?_⟩
  · rw [← eq]
    exact h.drained
  · rw [← eq]
    exact h.inputs
  · rw [← eq]
    exact h.returned
  · intro j le
    exact funext fun c => (w.channel c).stays (i := n) (done c) j le

theorem after (cold : v.state 0 = Pair.initial B)
    (running : ((v.state 32 1).ports 0 0).retired = false) (finish : v.Finished n) :
    32 < n := by
  apply Nat.lt_of_not_ge
  intro le
  have retired : ((v.state 32 1).ports 0 0).retired = true :=
    ((Native.persists v cold finish le).complete 1).retired 0 0
  exact Bool.false_ne_true (running.symm.trans retired)

theorem sameFinish (n : Nat) : early.Finished n ↔ late.Finished n := by
  have busy : ((early.state 32 1).ports 0 0).retired = false := by decide +kernel
  have other : ((late.state 32 1).ports 0 0).retired = false := by rw [← onward 32 (Nat.le_refl _)]; exact busy
  exact ⟨fun h => transferFinish rfl (onward n (Nat.le_of_lt (after rfl busy h))) h,
    fun k => transferFinish rfl (onward n (Nat.le_of_lt (after rfl other k))).symm k⟩

def First (v : Pair.Trace B) (n : Nat) :=
  v.Finished n ∧ ∀ i, i < n → ¬ v.Finished i

theorem earliest (h : v.Finished n) : ∃ m, First v m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prior : ∃ j, j < n ∧ v.Finished j
    · obtain ⟨j,lt,done⟩ := prior
      exact ih j lt done
    · exact ⟨n,h,fun i lt old => prior ⟨i,lt,old⟩⟩

theorem sample :
    early.Fair ∧ late.Fair ∧ future early = future late ∧
    ∃ n, 32 < n ∧ First early n ∧ First late n ∧
      ∃ a b x y, Line early 0 0 n firstL a ∧ Line early 0 0 n lastL b ∧
        Line late 0 0 n firstL x ∧ Line late 0 0 n lastL y ∧
        a.finish = 19 ∧ b.finish = 31 ∧ x.finish = 31 ∧ y.finish = 31 := by
  have f : early.Fair := Native.extendFair _ _
  have g : late.Fair := Native.extendFair _ _
  obtain ⟨_,h⟩ := early.actualFinish rfl f
  obtain ⟨n,u⟩ := earliest h
  have t : First late n := ⟨(sameFinish n).mp u.1,
    fun i lt hi => u.2 i lt ((sameFinish i).mpr hi)⟩
  have busy : ((early.state 32 1).ports 0 0).retired = false := by decide +kernel
  have lt := after rfl busy u.1
  have le := Nat.le_of_lt lt
  obtain ⟨a,aa⟩ := line rfl (survives actual.1 le)
  obtain ⟨b,bb⟩ := line rfl (survives actual.2.1 le)
  obtain ⟨x,xx⟩ := line rfl (survives actual.2.2.1 le)
  obtain ⟨y,yy⟩ := line rfl (survives actual.2.2.2 le)
  obtain ⟨p,q,r,s⟩ := cuts
  exact ⟨f,g,sameFuture,n,lt,u,t,a,b,x,y,aa,bb,xx,yy,
    once (takenMono _ _ _) aa.path.finish p,once (takenMono _ _ _) bb.path.finish q,
    once (takenMono _ _ _) xx.path.finish r,once (takenMono _ _ _) yy.path.finish s⟩

theorem noFutureDecoder :
    ¬ ∃ predict : Nat → Future → Item → Nat,
      ∀ (z : Pair.Trace launch) k e x, z.state 0 = Pair.initial launch → z.Fair →
        AllCurrent z → First z k → Line z 0 0 k e x → predict k (future z) e = x.finish := by
  rintro ⟨predict,correct⟩
  obtain ⟨f,g,eq,k,_,l,r,a,_,x,_,h,_,t,_,i,_,j,_⟩ := sample
  have earlier := (correct early k firstL a rfl f currentOffers.1 l h).trans i
  have later := (correct late k firstL x rfl g currentOffers.2 r t).trans j
  rw [eq] at earlier
  exact (show 19 ≠ 31 by decide) (earlier.symm.trans later)

#assert_proof_axioms sameFuture
#assert_proof_axioms transferFinish
#assert_proof_axioms after
#assert_proof_axioms sameFinish
#assert_proof_axioms earliest
#assert_proof_axioms sample
#assert_proof_axioms noFutureDecoder
#print axioms sameFuture
#print axioms transferFinish
#print axioms after
#print axioms sameFinish
#print axioms earliest
#print axioms sample
#print axioms noFutureDecoder
end Q1.Progress.Output.DispatchNegative.Lag
