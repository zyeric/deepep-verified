import AHSince

/-! A single reader's exact stored value can be stale. Strict
increase proves uniqueness on the B timeline. Its store covers every
earlier ordinal, including the no-copy path. -/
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


open Extra.Fifo (Cross once)
variable {charge mark amount : Nat} {l : Fin (col s xs).length}

structure Stored (u : Run a) (d : D) (s : S) (r : R) (i k : Nat) : Prop where
  event : u.Stores d r s i k
  rise : At (report u d s r) i k
  unique : ∀ j, At (report u d s r) j k → j = i
  done : ∀ q, q < k → Finished u d s r q i

theorem stored (init : u.state 0 = World.initial a) (write : u.Stores d r s i k) :
    Stored u d s r i k := by
  obtain ⟨lo,_,hi,_⟩ := u.storeProperties s k write
  change report u d s r i < k at lo
  change report u d s r (i+1) = k at hi
  have cross : Cross (report u d s r) i (k-1) := ⟨by omega,by omega⟩
  refine ⟨write,⟨by omega,hi⟩,?_,?_⟩
  · rintro j ⟨first,eq⟩
    exact once (f := report u d s r) (fun _ _ le => ((u.grows le).port d r).report s)
      ⟨by omega,by omega⟩ cross
  intro q lt
  exact finished u d s r init (Nat.lt_of_le_of_lt (by omega) (beforeStore u d s cross))

def Ballot (u : Run a) (c d : D) (s : S) (r : R) (xs : List Global)
    (charge amount : Nat) (l : Fin (col s xs).length) :=
  let votes := (col s xs).take l.val
  ∃ k j z write poll,
    Vote (spec a c d s) votes r amount k j ∧
    ForwardCredit.Cut (spec a c d s) (votes.take j.val) r k z ∧
    write < poll ∧ poll < charge ∧
    During u c d write xs z.val ∧ During u c d poll xs j.val ∧
    Stored u d s r write k ∧ RangeVote u d s r poll k ∧
    Choice u d s r poll k (votes.get j).action ∧ Since u d poll charge

theorem Occurs.ballot (occ : Occurs u c d mark s fs v xs o t)
    (before : charge < mark) (adv : At (issued u d s) charge amount)
    (paid : During u c d charge xs l.val)
    (commit : ((col s xs).get l).action = .coord .close)
    {j : Fin ((col s xs).take l.val).length}
    (dec : Vote (spec a c d s) ((col s xs).take l.val) r amount k j) :
    Ballot u c d s r xs charge amount l := by
  obtain ⟨poll,_,seen,vote,choice,b,index⟩ := occ.choice dec
  have low : j.val < l.val := Nat.lt_of_lt_of_le j.isLt (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have early := seen.order paid index (Nat.le_of_lt low)
  have cur : (board u d poll).cursor < 8 := by rw [vote.2.1]; exact r.isLt
  have lt : poll < charge := by
    have last := (close u d s adv).2.2.1
    apply Nat.lt_of_le_of_ne early
    intro eq
    rw [eq,last] at cur; contradiction
  obtain ⟨z,source⟩ := dec.source
  have part : ((col s xs).take l.val).take j.val <+: col s xs :=
    (List.take_prefix _ _).trans (List.take_prefix _ _)
  obtain ⟨write,_,stampAt,event⟩ := occ.rowTime (j := z) part source.1
  have sl := earlier (b := .row r (.batchStore ((a.cfg d r).owner.report s) k)) (j := z)
    part (by rw [source.1]; exact List.mem_singleton.mpr rfl)
  have prev := stampAt.order seen sl (Nat.le_trans (Nat.le_of_lt z.isLt) (by rw [List.length_take]; exact Nat.min_le_left _ _))
  have prior : write < poll := by
    apply Nat.lt_of_le_of_ne prev
    intro eq
    have logged := ((u.logged d r write).mp (by rw [event]; rfl)).1
    rw [eq,vote.1] at logged
    unfold ownerSite at logged
    split at logged <;> contradiction
  have init : u.state 0 = World.initial a := by
    obtain ⟨⟨_,_,_,h,_⟩,_⟩ := occ; exact h.init
  exact ⟨k,j,z,write,poll,dec,source,prior,lt,stampAt,seen,stored init event,vote,choice,
    occ.sameScan before adv paid commit dec.current seen cur⟩

#assert_proof_axioms stored
#assert_proof_axioms Occurs.ballot
end Q1.Progress.CreditBridge.Lift
