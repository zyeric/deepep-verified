import NWRun
import NWOpenCases

/-! Single-channel coverage and a converse credit bound at the
actual global cut. Neither statement assumes the other channel ever
finishes. The clients use the two different fields of the same seven
token payload on the original starvation and late-sample executions. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.DeepEP.Normal (Q F)
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting Event)
set_option maxRecDepth 65536
set_option maxHeartbeats 11500000

section Project
variable {B : Launch} {v : Pair.Trace B} {n t : Nat} {d : D} {r : R} {s : S} {e : Item}

/-- Local O1 delivery. Require completion only on the channel picked
by the original source/token partition. -/
theorem localRow (cold : v.state 0 = Pair.initial B) (wanted : wants B d r s t)
    (done : ∀ c, (t < B.cut s ↔ c = 0) → Complete (B.slice c) ((v.channel c).cut n)) :
    ∃ j, Has v n d r s t j := by
  obtain ⟨c,x,mem,eq,on⟩ := localize wanted
  have channel := Output.side (B := B) (c := c) mem
  rw [← eq] at channel
  have finish := done c channel
  let a := B.slice c
  let u := v.channel c
  let q := a.ticket d s x
  have lt : q < chose u d r s n := by rw [decidedAll u finish]; exact a.ticket_lt mem
  obtain ⟨i,hi,_,route⟩ := Output.decision (Native.coldChannel v cold c) lt
  rcases route with ⟨off,_⟩|⟨_,copy⟩
  · exact (Bool.false_ne_true (off.symm.trans on)).elim
  have consumed : issued u d r i < taken u d r n := by
    have full : taken u d r n = a.rows d r := (finish.windows d r).2.1
    rw [full]
    exact Nat.lt_of_lt_of_le copy.output.2
      (Nat.le_trans (issuedMono u d r _ _ hi) (Forward.tail_bound ((u.sound n).endp d r).reached))
  let item : Item := ⟨⟨c,issued u d r i⟩,s,q,x,i⟩
  exact ⟨item.row B d r,item,⟨mem,rfl,copy,consumed⟩,Prod.ext rfl eq.symm,rfl⟩

/-- Recover the strict credit bound from the very delivery of the
consumed item. An issued head is a necessary upper bound on the
applied one, not a claim that every issued credit was applied. -/
theorem rowCredit (cold : v.state 0 = Pair.initial B) (actual : Actual v d r n e) :
    e.ticket < (((v.channel e.point.channel).cut n).link d e.source).issued + 4 := by
  obtain ⟨clock,h⟩ := Output.line cold actual
  have before : clock.land+1 ≤ n := by
    have times := h.ordered
    omega
  let u := v.channel e.point.channel
  have reached : e.ticket < ((u.cut (clock.land+1)).link d e.source).published :=
    h.wire.delivery.2
  have bound := (u.valid n).links d e.source
  have sent := ((u.grows before).link d e.source).published
  exact Nat.lt_of_lt_of_le reached (Nat.le_trans sent (Nat.le_trans bound.visible
    (Nat.le_trans bound.submitted (Nat.le_trans bound.reserved (Nat.add_le_add_right bound.landed 4)))))
end Project

namespace Seven
open Independent (B starved stale fits)
variable {v : Pair.Trace B} {n : Nat}

def Unpaid (v : Pair.Trace B) :=
  ∀ i, (((v.channel 1).cut i).link 0 0).issued = 0

theorem starvedUnpaid : Unpaid starved := by
  intro i
  change (((Overlooked.run B).state i 1).scan 0).issued 0 = 0
  rw [Overlooked.right]
  rfl

theorem staleUnpaid : Unpaid stale := by
  intro i
  change ((((stale.channel 1).state i).scan 0).issued 0) = 0
  rw [Independent.blocked.same.clock]
  exact Extra.Reports.unpaid Independent.large _

theorem lostSix (cold : v.state 0 = Pair.initial B) (unpaid : Unpaid v) (n j : Nat) :
    ¬ Has v n 0 1 0 6 j := by
  rintro ⟨item,actual,key,_⟩
  have src : item.source = 0 := congrArg Prod.fst key
  have tok : (B.slice item.point.channel).first item.source + item.token = 6 := congrArg Prod.snd key
  have channel := Output.side (B := B) (c := item.point.channel) actual.member
  rw [tok,src] at channel
  have right : item.point.channel = 1 := by
    rcases two item.point.channel with eq | eq
    · exact ((by decide : ¬ 6 < B.cut 0) (channel.mpr eq)).elim
    exact eq
  rw [right,src] at tok
  have x4 : item.token = 4 := Nat.add_left_cancel (show 2 + item.token = 2 + 4 from tok)
  have ticket := actual.locate
  rw [src,right,x4] at ticket
  have wrap : 4 ≤ item.ticket := by rw [← ticket]; decide +kernel
  have need := rowCredit cold actual
  rw [right,src,unpaid n] at need
  exact Nat.not_lt_of_ge wrap need

theorem deliveredOne (cold : v.state 0 = Pair.initial B)
    (left : Complete (B.slice 0) ((v.channel 0).cut n)) : ∃ j, Has v n 0 1 0 1 j := by
  apply localRow cold Independent.table.hits.1
  intro c side
  have eq := side.mp (by decide)
  subst c
  exact left

def Observed {p : Posting v} (X : Execution (Event p) Nat) :=
  ∀ k, Exact (v := v) Independent.payload k (Cell X k)

/-- No choice of a new execution at a later cut. Observed can be
provided by a global run or any order relaxation proving Exact. -/
def Partial (v : Pair.Trace B) :=
  ∃ n, ∀ p : Posting v,
    (∃ X : Execution (Event p) Nat, Observed X) ∧
    ∀ X : Execution (Event p) Nat, Observed X →
      (∀ k, n ≤ k → ∃ j, Cell X k 0 1 0 1 j (.x 7) 16) ∧
      (∀ k j f a, ¬ Cell X k 0 1 0 6 j f a)

theorem witnessRows (cold : v.state 0 = Pair.initial B) (p : Posting v) :
    ∃ X : Execution (Event p) Nat, Observed X :=
  ⟨_,(fromHistory Independent.payload cold (witness Independent.payload cold p).2.1).outputs⟩

theorem partialRows (cold : v.state 0 = Pair.initial B) (unpaid : Unpaid v)
    (left : (v.channel 0).Fair) : Partial v := by
  obtain ⟨n,completed⟩ := left.terminates
  refine ⟨n,fun p => ⟨witnessRows cold p,?_⟩⟩
  intro X good
  constructor
  · intro k le
    obtain ⟨j,seen⟩ := deliveredOne cold (completed k le)
    exact ⟨j,((good k).1 0 1 0 1 j (.x 7) 16).mpr
      ⟨seen,(DLayout.seedWord B 0 1 0 1 7).trans (by decide +kernel)⟩⟩
  intro k j f a hit
  exact lostSix cold unpaid k j (((good k).1 0 1 0 6 j f a).mp hit).1

theorem bothPartial : Partial starved ∧ Partial stale := by
  have run := Overlooked.contrast Independent.payload fits
  exact ⟨partialRows rfl starvedUnpaid run.2.2.2.1,
    partialRows Independent.blocked.start staleUnpaid (Independent.blocked.peer 0 (by decide)).1⟩

#assert_proof_axioms starvedUnpaid
#assert_proof_axioms staleUnpaid
#assert_proof_axioms lostSix
#assert_proof_axioms deliveredOne
#assert_proof_axioms witnessRows
#assert_proof_axioms partialRows
#assert_proof_axioms bothPartial
#print axioms bothPartial
end Seven

#assert_proof_axioms localRow
#assert_proof_axioms rowCredit
end Q1.Progress.Output.Dispatch.Late.Night.AM
