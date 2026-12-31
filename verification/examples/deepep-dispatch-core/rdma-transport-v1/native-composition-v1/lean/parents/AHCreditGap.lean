import AHAgreement
import AHBreak
import AHClient

/-! Replace just the last decisive credit poll of a real five-ticket
run. An offered 1 admits ticket 4 even though a real applied endpoint
is at least 2. Admission remains safe by the native weaker receipt. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}


theorem noOne (init : u.state 0 = World.initial a) (d : D) (s : S) (j : Nat) :
    applied u d s j ≠ 1 := by
  intro eq
  have payment := paid u d s init (q := 0) (v := 1) (j := j) (by decide) (by omega)
  obtain ⟨i,b,m,_,hi,_,_,app,_,_,_,bound,_⟩ := payment.receipt
  have endAt : applied u d s (b+1) = m := app.2
  have next : applied u d s (b+1) ≤ applied u d s j := ((u.grows hi).link d s).applied
  omega

namespace Underpay
open Trial (actual input)

abbrev w := Input.warp 4
def offered : Attempt := ⟨.start 0 4,fun l => if l = activeLane 0 then some 1 else none⟩
def run (i : Nat) := replaceAt actual i offered

theorem decisive :
    ∃ i, Request actual 0 0 w i ∧ 2 ≤ applied actual 0 0 i := by
  obtain ⟨n,_,_,wrap⟩ := Trial.single
  obtain ⟨_,_,_,_,t,p,_,ticket,_,auth⟩ := wrap.audit
  have eq : t = 4 :=
    Drop.sameToken auth.token (by decide +kernel : 4 ∈ input.tokens 0 0)
      (ticket.trans (show input.ticket 0 0 4 = 4 by decide +kernel).symm)
  subst t
  obtain ⟨i,k,_,sample,_,_,enough⟩ := auth.history
  have positive := enough.positive
  have high := sample.2.2.2.1
  have exclude := noOne (u := actual) rfl 0 0 i
  exact ⟨i,sample.1,by omega⟩

theorem trigger (req : Request actual 0 0 w i) :
    (run i).site i = .start 0 4 ∧ ((run i).state i).waiting input (.start 0 4) ∧
    (((run i).state i).tx 0).cache 0 w = 0 := by
  obtain ⟨t,_,warp,wait,hit,need⟩ := req
  have small : t < 5 := ((input.mem 0 0 t).mp hit).1
  have wt := congrArg Fin.val warp
  change t % 7 = 4 at wt
  obtain rfl : t = 4 := by omega
  have equal := (sameBefore actual i offered).state (Nat.le_refl i)
  have site : (run i).site i = .start 0 4 := by rw [Run.site,run,changedAt]; rfl
  refine ⟨site,?_⟩
  unfold run
  rw [←equal]
  have h : ((actual.state i).tx 0).cache 0 w + 4 ≤ 4 := need
  exact ⟨wait,by omega⟩

theorem sampledOne (req : Request actual 0 0 w i) (gt : 2 ≤ applied actual 0 0 i) :
    Sampled (run i) 0 0 w i 1 ∧ Pack (run i) 0 4 i := by
  obtain ⟨site,wait,zero⟩ := trigger req
  have hit : 4 ∈ input.tokens 0 0 := by decide +kernel
  have need : (((run i).state i).tx 0).cache 0 w + 4 ≤ input.ticket 0 0 4 := by
    rw [zero]; decide +kernel
  have ask := sampled (run i) 0 0 w (i := i) ⟨4,site,rfl,wait,hit,need⟩
  have covers : 1 ≤ ((run i).state i).heads 0 0 := by
    rw [run,←(sameBefore actual i offered).state (Nat.le_refl i)]
    exact Nat.le_trans (by decide) gt
  have value : (run i).values i (.credit 0 0) (activeLane 0) = 1 := by
    have asked := ask.2.1
    unfold Run.site at asked
    rw [Run.values,World.values,ite_eq_left asked]
    unfold run
    rw [changedAt]
    exact Nat.min_eq_left covers
  have same : observed (run i) 0 0 w (i+1) = 1 := ask.2.2.1.symm.trans value
  rw [same] at ask
  refine ⟨ask,wait.2.1,?_⟩
  have yes : 4 < input.count 0 ∧ (((run i).state i).tx 0).packed 4 = false ∧
      (((run i).state i).tx 0).prior input 0 4 := wait
  rw [(run i).next,site]
  simp only [World.advance,Site.tx,ite_true,Tx.attempt,ite_eq_left yes,
    Tx.reserve,decide_eq_true_eq]
  intro d token
  rcases two d with rfl | rfl
  · simp only [Tx.sample,ite_eq_left (And.intro hit need),value,Nat.min_eq_left covers]
    decide +kernel
  · exact False.elim ((by decide +kernel : 4 ∉ input.tokens 1 0) token)

theorem impossible :
    ∃ i, Same actual (run i) i ∧ 2 ≤ applied (run i) 0 0 i ∧
      Sampled (run i) 0 0 w i 1 ∧ Pack (run i) 0 4 i ∧ Authority (run i) 0 0 4 i 0 ∧
      (∀ j, applied (run i) 0 0 j ≠ 1) ∧ Breaks (run i) 0 i := by
  obtain ⟨i,req,gt⟩ := decisive
  obtain ⟨sample,pack⟩ := sampledOne req gt
  have same : Same actual (run i) i := sameBefore actual i offered
  have high : 2 ≤ applied (run i) 0 0 i := by
    rw [applied,←same.state (Nat.le_refl _)]; exact gt
  have absent := noOne (u := run i) rfl 0 0
  have invalid : ¬ReadAt (run i) 0 i := by
    intro h
    obtain ⟨j,_,eq⟩ := h.credit 0 w sample.1
    exact absent j (eq.trans sample.2.2.1)
  exact ⟨i,same,high,sample,pack,authorized _ _ _ rfl pack (by decide +kernel)
    (by decide +kernel) (by decide +kernel),absent,
    breaksAt rfl (same.reads rfl (roundReads input 0 i)) invalid⟩

end Underpay

#assert_proof_axioms noOne
#assert_proof_axioms Underpay.impossible
end Q1.Progress.CreditBridge.Lift
