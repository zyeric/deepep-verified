import EVPhysical

/-! Uniqueness for concrete, reserved tickets. Nothing here derives
uniqueness of an unconstrained payment or of unrecorded physical stores. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open EveningC.SerialCut (program)
open Entrance Channel FieldOrder FieldOrder.Crossing Join
set_option maxRecDepth 65536
set_option maxHeartbeats 38000000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d c : D} {s : S} {q t send land i close report pack issue applyAt read request amount : Nat}
    {y : Checks p}
local notation "order0" => Join.guarded u h.cold p m
local notation "chosen" => Join.witness z p

def CoversTicket (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q : Nat) (y : Checks p)
    (t send land i close report pack issue applyAt read request amount : Nat) :=
  CheckRecord z p (Join.guarded u h.cold p m) (Join.witness z p) H Y
    y d c s 0 q t send land i close report ∧
  InspectionWindow z p (Join.witness z p) H y d c s q t pack land i ∧
  Uniform z p H Y y d c s q t send pack land issue applyAt read request amount

/-- Even when the new check or the choice of an old reader differs,
the reserved slot and the receipt force the same source token, pack,
FIFO issue, application, sample, requesting site and grant amount.
No equality is required between proof witnesses for old ballots. -/
theorem billUnique {t' pack' issue' applyAt' read' request' amount' : Nat}
    (r : EveningC.Reuse.Reserved v d m c s q t pack)
    (r' : EveningC.Reuse.Reserved v d m c s q t' pack')
    (bill : Native.Joint.Receipt (v.channel c) d s t pack issue applyAt read request amount)
    (other : Native.Joint.Receipt (v.channel c) d s t' pack' issue' applyAt' read' request' amount') :
    t = t' ∧ pack = pack' ∧ issue = issue' ∧ applyAt = applyAt' ∧
    read = read' ∧ request = request' ∧ amount = amount' := by
  obtain ⟨rfl,rfl⟩ := _root_.W2.Open.Landing.unique r r'
  exact ⟨rfl,rfl,bill.unique other⟩

theorem CoversTicket.only {y' : Checks p}
    {t' send' land' i' close' report' pack' issue' applyAt' read' request' amount' : Nat}
    (a : CoversTicket z p H Y d c s q y t send land i close report pack issue applyAt read request amount)
    (b : CoversTicket z p H Y d c s q y' t' send' land' i' close' report' pack' issue' applyAt' read' request' amount') :
    y = y' ∧ send = send' ∧ land = land' ∧ i = i' ∧ close = close' ∧ report = report' ∧
    t = t' ∧ pack = pack' ∧ issue = issue' ∧ applyAt = applyAt' ∧
    read = read' ∧ request = request' ∧ amount = amount' := by
  obtain ⟨post,deliv,inspect,finish,reported⟩ :=
    Native.Joint.uniqueSequence a.1.actual.path b.1.actual.path
  have key : y = y' := by
    apply Subtype.ext
    rw [a.1.named,b.1.named,inspect]
  exact ⟨key,post,deliv,inspect,finish,reported,
    billUnique a.2.1.reserved b.2.1.reserved a.2.2.permission.bill b.2.2.permission.bill⟩

/-- Choose the grant before all target visits. For every target
reader this includes the same complete row evidence under H,Y. -/
def Tickets (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :=
  ∀ d c s q, q < (B.slice c).total d s → 4 ≤ q →
    ∃ y t send land i close report pack issue applyAt read request amount,
      CoversTicket z p H Y d c s q y t send land i close report pack issue applyAt read request amount ∧
      (∀ r, ∀ x : Visit v d m, EveningC.Identifies x.row c s r q →
        x.row.item.token = t ∧ x.clock.pack = pack ∧ x.clock.send = send ∧ x.clock.land = land ∧
        H (Join.probe x p) = H y ∧ RowAt z p H Y x) ∧
      (∀ y' t' send' land' i' close' report' pack' issue' applyAt' read' request' amount',
        CoversTicket z p H Y d c s q y' t' send' land' i' close' report' pack' issue' applyAt' read' request' amount' →
        y = y' ∧ send = send' ∧ land = land' ∧ i = i' ∧ close = close' ∧ report = report' ∧
        t = t' ∧ pack = pack' ∧ issue = issue' ∧ applyAt = applyAt' ∧ read = read' ∧
        request = request' ∧ amount = amount')

theorem tickets (s0 : Shared z p H Y) : Tickets z p H Y := by
  intro d c s q bounds large
  obtain ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,record,window,pay⟩ :=
    s0.recorded.grants d c s q bounds large
  have r : CoversTicket z p H Y d c s q y t send land i close report pack issue applyAt read request amount :=
    ⟨record,window,pay⟩
  refine ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,r,?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => r.only⟩
  intro r' x id
  obtain ⟨deliv,submit,tok,mask0,life⟩ := pay.every r' x id
  have reserve := x.reserved
  rw [id.channel,id.sender,id.absolute] at reserve
  exact ⟨tok,(_root_.W2.Open.Landing.unique reserve window.reserved).2,submit,deliv,
    life.reads.1.trans mask0.symm,rowAt s0.strength.fixed s0.recorded x⟩

#assert_proof_axioms billUnique
#assert_proof_axioms CoversTicket.only
#assert_proof_axioms tickets
#print axioms tickets
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
