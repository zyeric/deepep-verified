import AHRowMatch

/-! One set of indices for all generations of an actual overwrite.
The read may be a nonendpoint. In that case the covering payment
strictly exceeds the value read and no read-from equality is inferred. -/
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

open Extra.Fifo (At)
open ForwardCredit (Origin Vote stamp)
open InFlight.Product (projectOne)

namespace NativeVote
structure Index where
  token : Nat
  pack : Nat
  lock : Nat
  issue : Nat
  apply : Nat
  read : Nat
  sample : Nat
  amount : Nat
  deriving DecidableEq

abbrev Index.warp (h : Index) := Input.warp h.token

structure Receipt (u : Run a) (d : D) (s : S) (i j : Nat) (h : Index) : Prop where
  install : Installed u d s i j
  wrap : 4 ≤ j
  ticket : a.ticket d s h.token = j
  mark : u.site i = .mark s h.token d
  pack : Pack u s h.token h.pack
  before : h.pack < h.lock
  after : h.lock < i
  entered : u.site h.lock = .mark s h.token d
  free : (((u.state h.lock).tx s).lane d).held = none
  locked : ∀ k, h.lock < k → k ≤ i → Hold u d s k j
  sampled : Sampled u d s h.warp h.read h.sample
  byPack : h.read ≤ h.pack
  last : ∀ k, h.read < k → k < i → ¬ Request u d s h.warp k
  cache : ∀ k, h.read < k → k ≤ i → observed u d s h.warp k = h.sample
  threshold : issued u d s h.issue + 2 ≤ h.amount
  issue : At (issued u d s) h.issue h.amount
  scan : u.site h.issue = .scan d
  unique : ∀ k, At (issued u d s) k h.amount → k = h.issue
  prior : h.issue < h.apply
  apply : u.site h.apply = .apply d s
  covers : Covers (applied u d s) h.sample h.read h.apply h.amount
  rows : ∀ r, ∃ poll write saved, Row u d s r h.issue h.amount poll write saved
  all : ∀ q, Reuses q j → q < h.sample ∧ q/4 < j/4 ∧ Authority u d s h.token h.pack q ∧
    ∀ r, Support u d s r q h.issue h.amount

variable {h h' : Index} {token : Nat}

theorem receipt (init : u.state 0 = World.initial a) (mark : Mark u d s i j) (wrap : 4 ≤ j) :
    ∃ h, Receipt u d s i j h := by
  have actual := installed u d s init mark
  obtain ⟨token,l,p,early,prior,_,ticket,pack,_,entered,free,locked,site,kept,all⟩ := actual.joined
  have auth := all (j-4) (by omega) (by omega)
  obtain ⟨read,claim,byPack,sample,last,fixed,paid⟩ := auth.history
  obtain ⟨issue,app,amount,first,second,high,cross,arrival,applyAt,commit,scan,money,only,_⟩ :=
    paid.receipt
  have eq := arrival.2
  subst amount
  have pos := paid.positive
  have low := cross.1
  have current : Mark u d s i (a.ticket d s token) := ticket.symm ▸ mark
  let h : Index := ⟨token,p,l,issue,app,read,claim,applied u d s (app+1)⟩
  refine ⟨h,actual,wrap,ticket,site,pack,early,prior,entered,free,locked,sample,byPack,
    lastRequest current auth last,?_,money,commit,scan,only,first,applyAt,
    ⟨second,show applied u d s app < claim by omega,high,rfl,
      fun _ _ le => ((u.grows le).link d s).applied⟩,issuedRows init commit,?_⟩
  · intro k lo hi
    change read < k at lo
    change observed u d s (Input.warp token) k = claim
    by_cases prev : k ≤ p+1
    · exact fixed _ lo prev
    rw [kept _ (by omega) hi]
    exact fixed _ (by omega) (Nat.le_refl _)
  rintro q ⟨old,slot⟩
  have one := sameSlot old slot
  have covered : q < claim := by omega
  exact ⟨covered,one.2,all q old slot,support u d s init commit (Nat.lt_of_lt_of_le covered high)⟩

theorem packedOnce (a : Pack u s token i) (b : Pack u s token j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (Bool.false_ne_true (b.1.symm.trans (packedMono u s lt a.2))).elim
  · exact eq
  exact (Bool.false_ne_true (a.1.symm.trans (packedMono u s gt b.2))).elim

theorem Receipt.only (x : Receipt u d s i j h) (y : Receipt u d s n j h') :
    i = n ∧ h = h' := by
  have m := markUnique u d s x.install.fresh y.install.fresh
  subst n
  have tok : h.token = h'.token := (Site.mark.inj (x.mark.symm.trans y.mark)).2.1
  have p := y.pack
  rw [←tok] at p
  have start := packedOnce x.pack p
  have lock : h.lock = h'.lock := by
    rcases Nat.lt_trichotomy h.lock h'.lock with lt|eq|gt
    · have held := x.locked _ lt (Nat.le_of_lt y.after)
      unfold Hold at held; rw [y.free] at held; contradiction
    · exact eq
    have held := y.locked _ gt (Nat.le_of_lt x.after)
    unfold Hold at held; rw [x.free] at held; contradiction
  have w : h.warp = h'.warp := congrArg Input.warp tok
  have request := x.sampled
  rw [w] at request
  have lr := x.byPack
  have rr := y.byPack
  have lp := x.before
  have ll := x.after
  have time : h.read = h'.read := by
    rcases Nat.lt_trichotomy h.read h'.read with lt|eq|gt
    · exact (x.last _ lt (by omega) (w.symm ▸ y.sampled.1)).elim
    · exact eq
    exact (y.last _ gt (by omega) request.1).elim
  rw [time] at request
  have seen := request.2.2.1.symm.trans y.sampled.2.2.1
  have cover := x.covers
  rw [time,seen] at cover
  obtain ⟨app,amount⟩ := y.covers.only cover
  have commit := x.issue
  rw [amount] at commit
  have paid := y.unique _ commit
  refine ⟨rfl,?_⟩
  cases h; cases h'
  simp only [Index.mk.injEq]
  exact ⟨tok,start,lock,paid,app,time,seen,amount⟩

#assert_proof_axioms receipt
#assert_proof_axioms Receipt.only
end NativeVote
end Q1.Progress.CreditBridge.Lift
