import AHUniqueBill

/-! Identify the application used by the F2 proof with the unique
covering application on B's own history. The argument also identifies
all eight B vote and store positions with their F2 frames. -/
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
variable {h : Index} {token issue app read pack amount : Nat}

theorem Receipt.source (x : Receipt u d s i j h)
    (time : NativeTimes u d s h.warp q issue app read pack i amount) :
    h.read = read ∧ h.sample = amount ∧ h.amount = amount ∧
      h.apply = app ∧ h.issue = issue := by
  obtain ⟨_,lt,byPack,prior⟩ := time.order
  have low := x.byPack
  have mid := x.before
  have hi := x.after
  have eq : h.read = read := by
    rcases Nat.lt_trichotomy h.read read with a|a|a
    · exact (x.last _ a (by omega) time.poll.1).elim
    · exact a
    exact (time.last _ a (by omega) x.sampled.1).elim
  subst read
  have claim := x.sampled.2.2.1.symm.trans time.poll.2.2.1
  have same := x.covers.exact.mpr ⟨app+1,lt,time.arrival.1.2.trans claim.symm⟩
  have money := same.trans claim
  have old := time.arrival.1.1
  have high := time.arrival.1.2
  have fresh : Covers (applied u d s) h.sample h.read app amount :=
    ⟨lt,by omega,Nat.le_of_eq claim,high,x.covers.increasing⟩
  have pay := (x.covers.only fresh).1
  have commit := time.commit.1
  rw [←money] at commit
  exact ⟨rfl,claim,money,pay.symm,(x.unique _ commit).symm⟩

def Recognized (u : Run a) (c d : D) (s : S) (i j : Nat) (h : Index) (fs : List Global) :=
  let g := spec a c d s
  h.sample = h.amount ∧
  ∃ p f act z, Occurs u c d i s fs p f act z ∧ joint act s = .land h.warp j ∧
    ∃ bill l m b, let frames := col s f
      Origin g frames h.warp ((p.input s).cache h.warp) bill l m b ∧
      bill.post.head = h.amount ∧ bill.pre.head + 2 ≤ h.amount ∧
      During u c d h.issue f l.val ∧ During u c d h.apply f m.val ∧ During u c d h.read f b.val ∧
      ∀ r poll write saved, Row u d s r h.issue h.amount poll write saved →
        Shared u c d s r f h.issue h.amount l poll write saved

theorem Receipt.recognized (x : Receipt u d s i j h) (path : Coupled u c d n t fs)
    (early : i < n) : Recognized u c d s i j h fs := by
  obtain ⟨_,_,_,tok,a',p',r',pack,lock,amount,_,_,_,_,_,site,
    state,f,act,next,occ,land,bill,all⟩ := path.allOld early x.install.fresh x.wrap
  have same := (Site.mark.inj (site.symm.trans x.mark)).2.1
  subst tok
  have wrap := x.wrap
  obtain ⟨_,_,auth,timing,_⟩ := all (j-4) ⟨by omega,by omega⟩
  obtain ⟨read,claim,paid,applyAt,issue⟩ := x.source timing
  have fixed : h.sample = h.amount := claim.trans paid.symm
  subst a' p' r'
  rw [←paid] at bill
  obtain ⟨b,l,m,w,origin,eq,_,inc,charge,appliedAt,seen,rows⟩ := bill
  exact ⟨fixed,state,f,act,next,occ,land,b,l,m,w,origin,eq,inc,charge,appliedAt,seen,
    fun r _ _ _ row => row.agrees (rows r)⟩

theorem Receipt.hasAccess (x : Receipt u d s i j h) (old : Reuses q j) (r : R) :
    ∃ poll write saved, Row u d s r h.issue h.amount poll write saved ∧
      write < poll ∧ poll < h.issue ∧ h.issue < h.apply ∧ h.apply < h.read ∧ h.read ≤ h.pack ∧
      h.pack < h.lock ∧ h.lock < i ∧ q < value u d s r poll ∧
      Finished u d s r q write ∧ Finished u d s r q i := by
  obtain ⟨poll,write,saved,row⟩ := x.rows r
  have high := Nat.lt_of_lt_of_le (x.all q old).1 x.covers.high
  have used := row.beforeUse high
  refine ⟨poll,write,saved,row,row.covers.prior,row.before,x.prior,x.covers.prior,x.byPack,
    x.before,x.after,Nat.lt_of_lt_of_le high (meaning row.vote).1,used,?_⟩
  have a := row.covers.prior
  have b := row.before
  have c := x.prior
  have d' := x.covers.prior
  have e := x.byPack
  have f := x.before
  have g := x.after
  obtain ⟨m,k,lt,hi,yes,copy⟩ := used
  exact ⟨m,k,lt,by omega,yes,copy⟩

#assert_proof_axioms Receipt.source
#assert_proof_axioms Receipt.recognized
#assert_proof_axioms Receipt.hasAccess
end NativeVote
end Q1.Progress.CreditBridge.Lift
