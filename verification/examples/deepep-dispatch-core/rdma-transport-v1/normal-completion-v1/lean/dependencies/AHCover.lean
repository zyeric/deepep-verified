import AHVoteOrder

/-! The unique first store covering a positive observation. This
covers the number; it is a value-matching endpoint exactly when the
value occurred. The control model does not attach a physical origin
to every read. -/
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
open Extra.Fifo (Cross once find realStore)
variable {amount poll write charge claim saved : Nat} {f : Nat → Nat}

structure Covers (f : Nat → Nat) (amount read index value : Nat) : Prop where
  prior : index < read
  low : f index < amount
  high : amount ≤ value
  real : f (index+1) = value
  increasing : ∀ i j, i ≤ j → f i ≤ f j

theorem Covers.cross (h : Covers f claim poll write saved) : Cross f write (claim-1) := by
  obtain ⟨_,lo,le,eq,_⟩ := h
  exact ⟨by omega,by omega⟩

theorem Covers.only (h : Covers f claim poll write saved) (other : Covers f claim poll j k) :
    j = write ∧ k = saved := by
  have eq := once h.increasing other.cross h.cross
  subst j
  exact ⟨rfl,other.real.symm.trans h.real⟩

theorem Covers.earliest (h : Covers f claim poll write saved) :
    ∀ i, claim ≤ f i ↔ write < i := by
  intro i
  constructor
  · intro enough
    exact Nat.lt_of_not_ge fun le =>
      Nat.not_lt_of_ge (Nat.le_trans enough (h.increasing i write le)) h.low
  intro prior
  exact Nat.le_trans h.high (Nat.le_trans (Nat.le_of_eq h.real.symm) (h.increasing _ _ prior))

theorem Covers.exact (h : Covers f claim poll write saved) :
    saved = claim ↔ ∃ i, i ≤ poll ∧ f i = claim := by
  constructor
  · intro eq; exact ⟨write+1,h.prior,h.real.trans eq⟩
  rintro ⟨i,_,eq⟩
  have early := (h.earliest i).mp (Nat.le_of_eq eq.symm)
  have le := h.increasing (write+1) i early
  rw [h.real,eq] at le
  exact Nat.le_antisymm le h.high

theorem Covers.skipped (h : Covers f claim poll write saved) (miss : saved ≠ claim) :
    ∀ j, f j ≠ claim := by
  have hi := Nat.lt_of_le_of_ne h.high (Ne.symm miss)
  exact nonendpoint h.increasing h.low (Nat.lt_of_lt_of_eq hi h.real.symm)

def value (u : Run a) (d : D) (s : S) (r : R) (i : Nat) :=
  if (u.state i).asks a (activeLane s) (u.site i) = some (.retired d r)
  then a.total d s else raw u d s r i

theorem meaning (vote : RangeVote u d s r poll amount) :
    amount ≤ value u d s r poll ∧ value u d s r poll ≤ report u d s r poll ∧
    ∃ op, Choice u d s r poll (value u d s r poll) op := by
  rcases vote with ⟨_,_,le,⟨ask,flag,stop⟩ | ⟨read,ok⟩⟩
  · have saved : report u d s r poll = a.total d s :=
      (((u.sound poll).endp d r).bounds.ended stop).2.2 s
    rw [value,ite_eq_left ask]
    exact ⟨Nat.le_trans le (Nat.le_of_eq saved),Nat.le_of_eq saved.symm,
      .coord (.flag r true),.inr ⟨rfl,rfl,ask,flag,stop⟩⟩
  rw [value,ite_eq_right (by rw [read]; simp)]
  exact ⟨ok,Nat.min_le_right _ _,.coord (.head r _),.inl ⟨rfl,read,rfl⟩⟩

theorem ofChoice (h : Choice u d s r poll claim op) :
    value u d s r poll = claim := by
  rcases h with ⟨_,ask,eq⟩|⟨_,eq,ask,_⟩
  · simp [value,ask,eq]
  simp [value,ask,eq]

structure Row (u : Run a) (d : D) (s : S) (r : R)
    (charge amount poll write saved : Nat) : Prop where
  before : poll < charge
  vote : RangeVote u d s r poll amount
  openPass : Since u d poll charge
  store : Stored u d s r write saved
  covers : Covers (report u d s r) (value u d s r poll) poll write saved

theorem rowFor (init : u.state 0 = World.initial a) (v : RangeVote u d s r poll amount)
    (prior : poll < charge) (openPass : Since u d poll charge) (pos : 0 < amount) :
    ∃ write saved, Row u d s r charge amount poll write saved := by
  let l := value u d s r poll
  have lo : 0 < l := Nat.lt_of_lt_of_le pos (meaning v).1
  have le : l ≤ report u d s r poll := (meaning v).2.1
  have zero : report u d s r 0 = 0 := by rw [report,Run.cut,init]; rfl
  obtain ⟨j,before,cross⟩ := find zero (by omega : l-1 < report u d s r poll)
  obtain ⟨h,_⟩ := realStore u d s r init cross
  have prev := cross.1
  have next := cross.2
  exact ⟨j,_,prior,v,openPass,stored init h,
    before,show report u d s r j < l by omega,show l ≤ report u d s r (j+1) by omega,rfl,
      fun _ _ x => ((u.grows x).port d r).report s⟩

theorem issuedRows (init : u.state 0 = World.initial a) (rise : At (issued u d s) charge amount)
    (r : R) : ∃ poll write saved, Row u d s r charge amount poll write saved := by
  obtain ⟨i,hi,v,pass⟩ := ballot u d s init rise r
  have inc := rise.1
  have eq := rise.2
  exact ⟨i,rowFor init v hi pass (by omega)⟩

#assert_proof_axioms Covers.exact
#assert_proof_axioms issuedRows
end NativeVote
end Q1.Progress.CreditBridge.Lift
