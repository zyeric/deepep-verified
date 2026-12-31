import EATicket
import DFinite

/-! Full alignment of A's all-word credit birth, RC's old native
invoice and the chosen output line. Only the logical first occurrence
is identified. No hardware read-from is inferred for a control word. -/
namespace Q1.Progress.Output.Dispatch.Funding
open CreditBridge CreditBridge.Lift Native.Joint
open Q1.Progress.Evening (Provider PaidAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {r : R} {e : Item}
    {w : Clocks} {k : NativeVote.Index} {t : Stamp}

def index (t : Stamp) : NativeVote.Index :=
  ⟨t.token,t.pack,t.lock,t.issue,t.apply,t.read,t.amount,t.amount⟩

theorem delivery (cut : Cut v n) (ready : Provider v n) :
    Q1.Progress.Evening.Delivery v n :=
  ⟨ready,cut.done,cut.history,ready.domain,
    (endpoints_iff cut.done.complete).mpr ready.histories,
    (finite_iff cut.cold cut.done.complete).mpr ready.histories⟩

theorem align (line : Line v d r n e w) (bill : Bill v d n e w k)
    (a : Epoch B e.point.channel (v.channel e.point.channel) d e.source e.ticket n t)
    (exactRead : PaidAt v e.point.channel d e.source t) : k = index t := by
  let x := bill.paid.paid
  let y := a.paid.bill
  obtain ⟨tok,start,_,mark⟩ := line.installation.unique a.installed
  have token := bill.sameToken.trans tok
  have pack := bill.samePack.trans start
  have held : k.lock = t.lock := by
    rcases Nat.lt_trichotomy k.lock t.lock with lt|eq|gt
    · have clash := x.locked _ lt (Nat.le_trans (Nat.le_of_lt a.installed.order.2)
        (Nat.le_of_eq mark.symm))
      unfold Hold at clash
      rw [a.installed.acquired.2] at clash
      contradiction
    · exact eq
    · have clash := a.installed.held _ gt (Nat.le_trans (Nat.le_of_lt x.after) (Nat.le_of_eq mark))
      unfold Hold at clash
      rw [x.free] at clash
      contradiction
  have warp : k.warp = Input.warp t.token := congrArg Input.warp token
  have rd := x.sampled
  rw [warp] at rd
  have time : k.read = t.read := by
    rcases Nat.lt_trichotomy k.read t.read with lt|eq|gt
    · have no := x.last _ lt (Nat.lt_of_le_of_lt exactRead.bound.2
        (Nat.lt_of_lt_of_eq (Nat.lt_trans a.installed.order.1 a.installed.order.2) mark.symm))
      rw [warp] at no
      exact (no y.sampled.1).elim
    · exact eq
    · exact (y.lastRead _ gt (Nat.le_trans x.byPack (Nat.le_of_eq pack)) rd.1).elim
  rw [time] at rd
  have sampled : k.sample = t.amount := rd.2.2.1.symm.trans exactRead.amount
  have cov := x.covers
  rw [time,sampled] at cov
  let u := v.channel e.point.channel
  have same : NativeVote.Covers (Extra.Fifo.applied u d e.source) t.amount t.read
      t.apply t.amount :=
    ⟨exactRead.bound.1,Nat.lt_of_lt_of_eq (exactRead.birth.first t.apply (Nat.lt_succ_self _)) exactRead.amount,Nat.le_refl _,
      exactRead.birth.value.trans exactRead.amount,fun _ _ le => ((u.grows le).link d e.source).applied⟩
  obtain ⟨applyTime,amount⟩ := same.only cov
  have issued := x.issue
  rw [amount] at issued
  have issue := y.actual.cover.unique _ issued
  cases k
  simp only [index,NativeVote.Index.mk.injEq]
  exact ⟨token,pack,held,issue,applyTime,time,sampled,amount⟩

structure Grant (v : Pair.Trace B) (d : D) (n : Nat) (e : Item) (w : Clocks) (t : Stamp) : Prop where
  original : Epoch B e.point.channel (v.channel e.point.channel) d e.source e.ticket n t
  origin : PaidAt v e.point.channel d e.source t
  billed : Bill v d n e w (index t)
  times : t.token = e.token ∧ t.pack = w.pack ∧ t.lock = w.acquire ∧ t.mark = w.mark
  fixed : ∀ h, Bill v d n e w h → h = index t

theorem grant (cut : Cut v n) (ready : Provider v n) (line : Line v d r n e w)
    (large : 4 ≤ e.ticket) :
    ∃ t, Grant v d n e w t ∧ ∀ s, Grant v d n e w s → s = t := by
  have lt := (B.slice e.point.channel).ticket_lt line.observed.member
  rw [line.observed.locate] at lt
  obtain ⟨t,epoch,read⟩ := (delivery cut ready).ticket large lt
  obtain ⟨k,bill,_⟩ := paidAt cut line large
  have eq := align line bill epoch read
  subst k
  exact ⟨t,⟨epoch,read,bill,epoch.installed.unique line.installation,
    fun _ z => align line z epoch read⟩,fun _ x => x.original.unique epoch⟩

#assert_proof_axioms delivery
#assert_proof_axioms align
#assert_proof_axioms grant
#print axioms grant
end Q1.Progress.Output.Dispatch.Funding
