import EVSettlement

/-! All later uses of the same wrapped ticket are tied to one receipt.
The grant and data queue observations use the identical paired state,
before quantification over the reader. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue byCut prefixAt label uniqueLabel)
open Q1.Progress.Evening (Provider)
open N9.CoordinatorWindow.Projected (activeLane)
open Extra.Fifo (landed)
open WireLog (cutAt)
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
local notation "ch" => v.channel c
local notation "endpoint0" => landed (ch) d s (land+1)
local notation "maskX" => _root_.W2.Mask.execution

structure Billed (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q : Nat) (y : Checks p)
    (t send land i close report pack issue applyAt read request amount : Nat) : Prop extends
    Staged z p H Y d c s q y t send land i close report pack issue applyAt read request amount where
  ordered : issue < applyAt ∧ applyAt < read ∧ read ≤ pack ∧ pack < send ∧ send < land ∧
    land < i ∧ i < close ∧ close < report ∧ report < m
  funded : amount ∈ (cutAt v (issue+1)).grants c d s
  sent : landed (v.channel c) d s (land+1) ∈ (cutAt v (send+1)).data c d s
  distinct : ∀ k, amount ∈ (cutAt v k).grants c d s →
    landed (v.channel c) d s (land+1) ∉ (cutAt v k).data c d s
  targets : ∀ r, ∀ x : Visit v d m, EveningC.Identifies x.row c s r q →
    x.row.item.token = t ∧ x.clock.pack = pack ∧ x.clock.send = send ∧ x.clock.land = land ∧
    H (Join.probe x p) = H y ∧ RowAt z p H Y x
  unique : ∀ y' t' send' land' i' close' report' pack' issue' applyAt' read' request' amount',
    CoversTicket z p H Y d c s q y' t' send' land' i' close' report' pack' issue' applyAt' read' request' amount' →
    y = y' ∧ send = send' ∧ land = land' ∧ i = i' ∧ close = close' ∧ report = report' ∧
    t = t' ∧ pack = pack' ∧ issue = issue' ∧ applyAt = applyAt' ∧ read = read' ∧
    request = request' ∧ amount = amount'

def Billing (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :=
  ∀ d c s q, q < (B.slice c).total d s → 4 ≤ q →
    ∃ y t send land i close report pack issue applyAt read request amount,
      Billed z p H Y d c s q y t send land i close report pack issue applyAt read request amount

theorem billing (g : Realized z p H Y) : Billing z p H Y := by
  intro d c s q valid large
  obtain ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,r,targets,unique⟩ :=
    g.ledger d c s q valid large
  have ok := staged r
  obtain ⟨early,prior,lo,_,_⟩ := r.2.2.clocks
  obtain ⟨arrive,more⟩ := r.1.actual.path.clocks
  obtain ⟨a,x,id⟩ := r.2.2.existsTarget
  obtain ⟨_,px,sx,_⟩ := targets a x id
  have before : pack < send := by
    rw [← px,← sx]
    have path := x.line.ordered
    omega
  refine ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,ok,
    ⟨early,prior,lo,before,arrive,more⟩,(ok.queue _).mpr ⟨Nat.lt_succ_self _,early⟩,
    (ok.payload _).mpr ⟨Nat.lt_succ_self _,arrive⟩,?_,targets,unique⟩
  intro k funded sent
  have le := ((ok.queue _).mp funded).2
  have lt := ((ok.payload _).mp sent).1
  omega

#assert_proof_axioms billing
#print axioms billing
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
