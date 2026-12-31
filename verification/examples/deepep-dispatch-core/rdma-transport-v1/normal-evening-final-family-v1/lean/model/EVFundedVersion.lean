import EVInspection
import EVSame

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

open WireBridge (FundedRelay)
open EveningC (Read)
variable {c : D} {q send land close report pack issue applyAt read request amount : Nat}
    {y : Checks p}
local notation "maskX" => _root_.W2.Mask.execution
local notation "maskP" => _root_.W2.Mask.program

structure Repayment (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d c : D) (s : S) (q : Nat) (y : Checks p)
    (t send land i close report pack issue applyAt read request amount : Nat) : Prop where
  bill : Billed z p H Y d c s q y t send land i close report pack issue applyAt read request amount
  wire : FundedRelay z p H Y y d c s q t send pack land issue applyAt read request amount
  rows : ∀ r, ∀ x : Visit v d m, EveningC.Identifies x.row c s r q →
    x.row.item.token = t ∧ x.clock.pack = pack ∧ x.clock.send = send ∧ x.clock.land = land ∧
    H (Join.probe x p) = H y ∧ Inspected z p H Y x ∧
      ∀ f k w a,
        let P := maskP (WireBridge.code z p H) (WireBridge.slice z p k)
        let T := maskX (WireBridge.run z p H Y) (WireBridge.slice z p k)
        let expected := m ≤ k ∧ w = emitter z p x f ∧ a = reconstruct z p Y x f
        (Read P T (.inl (.inl (DHost.sample (z.observers.host d) x.row f))) (.inl w) a ↔ expected) ∧
        (Read P T (.inl (.inl (queueRead z x.row f))) (.inl w) a ↔ expected)

theorem wiredRead (g : Resolved z p H Y) (mix : CanonicalExecution z p H Y)
    (x : Visit v d m) (f : F) (k : Nat) (w : Carrier z p) (a : Nat) :
    let P := maskP (WireBridge.code z p H) (WireBridge.slice z p k)
    let T := maskX (WireBridge.run z p H Y) (WireBridge.slice z p k)
    let expected := m ≤ k ∧ w = emitter z p x f ∧ a = reconstruct z p Y x f
    (Read P T (.inl (.inl (DHost.sample (z.observers.host d) x.row f))) (.inl w) a ↔ expected) ∧
    (Read P T (.inl (.inl (queueRead z x.row f))) (.inl w) a ↔ expected) := by
  have gates := ((g.copied d x).row.fields f).readback k w a
  rw [rebuilt x g.recorded]
  exact ⟨(mix.reads k _ _ _).trans gates.1,(mix.reads k _ _ _).trans gates.2⟩

theorem repay (g : Resolved z p H Y) (mix : CanonicalExecution z p H Y) (big : 4 ≤ q)
    (a : Billed z p H Y d c s q y t send land i close report pack issue applyAt read request amount) :
    Repayment z p H Y d c s q y t send land i close report pack issue applyAt read request amount := by
  have funded := WireBridge.fundedRelay g.strength.fixed a.ticket.1 a.ticket.2.1 a.ticket.2.2 big
  refine ⟨a,funded,?_⟩
  intro r x key
  obtain ⟨tok,pk,sn,ln,same,_⟩ := a.targets r x key
  exact ⟨tok,pk,sn,ln,same,inspect g x,wiredRead g mix x⟩

def Repayments (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :=
  ∀ d c s q, q < (B.slice c).total d s → 4 ≤ q →
    ∃ y t send land i close report pack issue applyAt read request amount,
      Repayment z p H Y d c s q y t send land i close report pack issue applyAt read request amount

theorem repayments (g : Resolved z p H Y) (mix : CanonicalExecution z p H Y) :
    Repayments z p H Y := by
  intro d c s q valid big
  obtain ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,a⟩ :=
    g.balance d c s q valid big
  exact ⟨y,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,repay g mix big a⟩

#assert_proof_axioms wiredRead
#assert_proof_axioms repay
#assert_proof_axioms repayments
#print axioms repayments
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
