import AHControls

/-! Two identical route masks on the very same slot at different
generations. Both are checked, in order, by every reader. An old
read after the overwrite or a future generation before it is impossible. -/
namespace Q1.Progress.CreditBridge.Lift
open N9.CoordinatorWindow.Projected (activeLane laneSource lane_source_active)
open CommVerify.Readers
open ForwardCredit (State Step Action Spec Payment)
open Extra.Fifo (applied issued report)

open ForwardCredit.Pipeline (Act Prefix joint)
open InFlight.Product (projectOne Private)
variable {a : Input} {u : Run a} {c d : D} {s : S} {i : Nat}
  {v m t : P} {o : Move} {xs ys fs : List Global} {k : List Tag} {z : F}

variable {n j q k : Nat} {w : W} {r : R} {f : Global} {b : Tag}
  {x y z' : F} {g : Spec 8} {op : A}

open N9.ForwarderBatch (Event)

theorem Landing.before (paid : Landing u c d s n i j q fs) (r : R) :
    Finished u d s r q i := by
  obtain ⟨token,pack,lock,read,amount,byPack,early,prior,_,_,_,_,_,_,_,invoice,_⟩ := paid.joined
  obtain ⟨l,b,lo,hi,_,_,_,_,_,_,proof⟩ := invoice.source
  obtain ⟨h,k,lower,upper,_,_,done,_⟩ := (proof r).witness
  obtain ⟨a,m,lt,endAt,checked,copy⟩ := done
  exact ⟨a,m,lt,by omega,checked,copy⟩

theorem finishAt (init : u.state 0 = World.initial a) (done : Complete a (u.cut n))
    (limit : j < a.total d s) (r : R) : Finished u d s r j n := by
  have head : ((u.state n).ports d r).report s = a.total d s := done.reports d r s
  exact (safe u init n).complete d s r j
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq limit head.symm) (rowBounds (u.sound n) d s r).1)

def ReaderOccurrence (u : Run a) (c d : D) (r : R) (i : Nat) (fs : List Global) (e : Event) :=
  ∃ p f act z, Occurs u c d i 0 fs p f act z ∧ (p.input 0).lane r = u.owner d r i ∧
    ForwardCredit.Pipeline.localOp r act = .upstream (.reader r e)

structure Generations (u : Run a) (c d : D) (s : S) (r : R) (n i j q : Nat)
    (fs : List Global) : Prop where
  finished : Finished u d s r q i ∧ Finished u d s r j n
  separated : ∃ first second, first < i ∧ i < second ∧ second < n ∧
    Inspect u d s r q first ∧ Inspect u d s r j second ∧
    (¬present (u.state first) d s j) ∧ (¬present (u.state second) d s q) ∧
    ReaderOccurrence u c d r first fs (.inspect s q (q%4) ((a.cfg d r).mask s q)) ∧
    ReaderOccurrence u c d r second fs (.inspect s j (j%4) ((a.cfg d r).mask s j))
  noFuture : ∀ k, k ≤ i → ¬present (u.state k) d s j
  noPast : ∀ k, i < k → ¬present (u.state k) d s q

theorem Coupled.generations (h : Coupled u c d n t fs) (done : Complete a (u.cut n))
    (paid : Landing u c d s n i j q fs) (r : R) : Generations u c d s r n i j q fs := by
  obtain ⟨token,_,_,_,_,_,_,_,eq,_,_,_,auth,_⟩ := paid.joined
  have limit : j < a.total d s := eq ▸ auth.ticket
  have notYet (k : Nat) (le : k ≤ i) (claimed : present (u.state k) d s j) : False :=
    paid.installed.fresh.1 (coveredMono u d s le claimed.1)
  have tooLate (k : Nat) (lt : i < k) (claimed : present (u.state k) d s q) : False :=
    claimed.2 j paid.reuse.1 paid.reuse.2.1 (coveredMono u d s lt paid.installed.fresh.2)
  have early := paid.before r
  have late := finishAt h.init done limit r
  refine ⟨⟨early,late⟩,?_,notYet,tooLate⟩
  obtain ⟨first,before,old,prior,seen,_⟩ := early
  obtain ⟨second,after,next,later,checked,_⟩ := late
  have past : i < second := Nat.lt_of_not_ge fun bad => notYet second bad checked.2.2
  have lt : first < i := Nat.lt_trans old prior
  have hi := paid.time
  exact ⟨first,second,lt,past,by omega,seen,checked,notYet _ (Nat.le_of_lt lt),tooLate _ past,
    h.reader (by omega) seen.1,h.reader (by omega) checked.1⟩

namespace Controls
open Trial (five input)
abbrev run := (Pair.client five).channel 0

theorem sameValue :
    (∀ r, (input.cfg 0 r).mask 0 0 = (input.cfg 0 r).mask 0 4) ∧
    (input.records 0 0)[0]? = some ⟨0,0,1⟩ ∧ (input.records 0 0)[4]? = some ⟨0,4,1⟩ ∧
    0 % 4 = 4 % 4 ∧ 0 / 4 ≠ 4 / 4 ∧
    ∃ n t f b i, (Pair.client five).Finished n ∧ HistorySafe run n ∧ Coupled run 0 0 n t f ∧
      b < i ∧ Crossing run 0 0 0 4 n b f ∧ Landing run 0 0 0 n i 4 0 f ∧
      (∀ r, Generations run 0 0 0 r n i 4 0 f) := by
  obtain ⟨n,done,_,t,f,i,h,paid⟩ := fifth
  obtain ⟨b,change⟩ := h.crossing (done.complete 0) (s := 0) (token := 4)
    (by decide +kernel) (by decide +kernel)
  have before : b < i := Nat.lt_of_not_ge fun bad =>
    change.still.2 (coveredMono run 0 0 (Nat.succ_le_succ bad) paid.installed.fresh.2)
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide,by decide,
    n,t,f,b,i,done,safe run rfl n,h,before,change,paid,h.generations (done.complete 0) paid⟩

end Controls

#assert_proof_axioms Coupled.generations
#assert_proof_axioms Controls.sameValue
#print axioms Controls.sameValue
end Q1.Progress.CreditBridge.Lift
