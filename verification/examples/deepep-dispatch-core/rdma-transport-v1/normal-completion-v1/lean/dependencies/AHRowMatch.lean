import AHCover

/-! A single active lane's actual vote within the pass. The F2
frame proof and the native safety proof have the same poll and the
same source store whenever that F2 witness exists. -/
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
variable {amount poll write charge claim saved mark : Nat} {r' : R} {l : Fin (col s xs).length}

theorem lower (h : RangeVote u d s r poll k) (le : amount ≤ k) :
    RangeVote u d s r poll amount := by
  obtain ⟨site,cur,hi,which⟩ := h
  refine ⟨site,cur,Nat.le_trans le hi,?_⟩
  rcases which with bit|⟨ask,high⟩
  · exact .inl bit
  exact .inr ⟨ask,Nat.le_trans le high⟩

theorem Row.unique (row : Row u d s r charge amount poll write saved)
    (alt : Row u d s r charge amount i j k) :
    i = poll ∧ j = write ∧ k = saved := by
  have eq := (rankIff alt.vote row.vote alt.openPass row.openPass alt.before row.before).2.mpr rfl
  subst i
  exact ⟨rfl,row.covers.only alt.covers⟩

theorem Row.orders (row : Row u d s r charge amount poll write saved)
    (other : Row u d s r' charge amount i j k) :
    poll < i ↔ r.val < r'.val :=
  (rankIff row.vote other.vote row.openPass other.openPass row.before other.before).1

theorem Row.beforeUse (row : Row u d s r charge amount poll write saved) (lt : q < amount) :
    Finished u d s r q write := row.store.done q
  (Nat.lt_of_lt_of_le lt (Nat.le_trans (meaning row.vote).1 row.covers.high))

theorem Row.endpoint (row : Row u d s r charge amount poll write saved)
    (ok : ReadAt u d poll) : saved = value u d s r poll := by
  apply row.covers.exact.mpr
  obtain ⟨_,_,_,⟨ask,_,stop⟩|⟨ask,_⟩⟩ := row.vote
  · rw [value,ite_eq_left ask]
    exact ⟨poll,Nat.le_refl _,(((u.sound poll).endp d r).bounds.ended stop).2.2 s⟩
  rw [value,ite_eq_right (by rw [ask]; simp)]
  exact ok.scan s r ask

theorem Row.retired (row : Row u d s r charge amount poll write saved)
    (ask : (u.state poll).asks a (activeLane s) (u.site poll) = some (.retired d r)) :
    saved = a.total d s := by
  have hi := (((u.sound poll).endp d r).bound s)
  have top : report u d s r poll ≤ a.total d s := Nat.le_trans hi ((u.sound poll).tailBound d s)
  have le := row.covers.high
  have endAt := row.covers.real
  have prior := row.covers.increasing (write+1) poll row.covers.prior
  rw [value,ite_eq_left ask] at le
  omega

def Shared (u : Run a) (c d : D) (s : S) (r : R) (xs : List Global)
    (charge amount : Nat) (l : Fin (col s xs).length) (poll write saved : Nat) :=
  let votes := (col s xs).take l.val
  poll < charge ∧ ∃ j z,
    Vote (spec a c d s) votes r amount saved j ∧
    ForwardCredit.Cut (spec a c d s) (votes.take j.val) r saved z ∧
    During u c d write xs z.val ∧ During u c d poll xs j.val ∧
    Choice u d s r poll saved (votes.get j).action ∧ saved = value u d s r poll ∧
    ∀ q, q < saved → OrderedUses u c d s r xs q write z.val

theorem Row.agrees (row : Row u d s r charge amount poll write saved)
    (proof : Traced u c d s r xs charge amount l) :
    Shared u c d s r xs charge amount l poll write saved := by
  obtain ⟨k,j,z,h,p,dec,source,lo,early,storeTime,voteTime,real,vote,choice,current,uses⟩ := proof
  have eq := (rankIff vote row.vote current row.openPass early row.before).2.mpr rfl
  subst p
  have read := ofChoice choice
  have exact := row.covers.exact.mpr ⟨h+1,lo,real.rise.2.trans read.symm⟩
  have valueEq := exact.trans read
  clear read
  subst k
  have storeEq := row.store.unique h real.rise
  subst h
  exact ⟨early,j,z,dec,source,storeTime,voteTime,choice,exact,uses⟩

theorem matchedRow (proof : Traced u c d s r xs charge amount l) :
    ∃ poll write saved, Row u d s r charge amount poll write saved ∧
      Shared u c d s r xs charge amount l poll write saved := by
  obtain ⟨k,j,z,h,p,dec,source,lo,early,storeTime,voteTime,real,vote,choice,current,uses⟩ := proof
  have eq := ofChoice choice
  have lt : report u d s r h < k := Nat.lt_of_lt_of_eq real.rise.1 real.rise.2
  exact ⟨p,h,k,⟨early,lower vote dec.covers,current,real,lo,by rw [eq]; exact lt,
    Nat.le_of_eq eq,real.rise.2,fun _ _ le => ((u.grows le).port d r).report s⟩,
    early,j,z,dec,source,storeTime,voteTime,choice,eq.symm,uses⟩

#assert_proof_axioms Row.orders
#assert_proof_axioms Row.retired
#assert_proof_axioms Row.agrees
#assert_proof_axioms matchedRow
end NativeVote
end Q1.Progress.CreditBridge.Lift
