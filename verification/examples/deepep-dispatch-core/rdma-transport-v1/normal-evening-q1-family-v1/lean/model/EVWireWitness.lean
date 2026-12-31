import EVSame

/-! A client of the actual constructed model. Two same-value RDMA
inspections have distinct physical RF versions. The older inspection
does not copy. It still contributes a control handoff to the newer one. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Posting)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join Independent
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {m : Nat} {h : Provider good m} {done : good.Finished m}
    {z : Supplied Independent.payload Independent.fits h done}
    {p : Posting good} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {x y : Checks p}

structure ExampleRelay (z : Supplied Independent.payload Independent.fits h done)
    (p : Posting good) (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x y : Checks p) : Prop where
  original : Settled z p H Y x y
  equal : (run z p H Y).readValue (.inl (.inr x)) = (run z p H Y).readValue (.inl (.inr y))
  different : (run z p H Y).readsFrom (.inl (.inr x)) ≠ (run z p H Y).readsFrom (.inl (.inr y))
  ordered : (run z p H Y).coherence ((run z p H Y).readsFrom (.inl (.inr x)))
    ((run z p H Y).readsFrom (.inl (.inr y)))
  bill : ∃ t send land pack issue applyAt read request amount,
    FundedRelay z p H Y y 0 1 0 4 t send pack land issue applyAt read request amount ∧
    0 < amount ∧ Live z p issue (.inr x) ∧ ¬Live z p issue (.inl (H y)) ∧
    Relay z p H Y (.inr x) (giveAt 1 0 0 applyAt) (takeAt 1 0 0 read) (.inl (H y)) amount

theorem exampleRelay (full : SameExecution z p H Y) (case0 : Settled z p H Y x y) :
    ExampleRelay z p H Y x y := by
  have older := case0.aliasing.older.key
  have newer := case0.aliasing.newer.key
  obtain ⟨_,_,_,_,_,_,target,_⟩ := case0.aliasing.newer.pair
  obtain ⟨y0,t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,row,_,pay⟩ :=
    full.payments 0 1 0 4 target.actual.path.inspect.live.2.2.2 (Nat.le_refl _)
  have eq := row.key.only newer
  subst y0
  obtain ⟨_,_,_,_,_,_,account,each⟩ := pay.all 0 (by decide) rfl
  obtain ⟨_,_,_,_,x0,clear,flow,_⟩ := each 0
  have same := clear.record.key.only older
  subst x0
  exact ⟨case0,case0.aliasing.equal,
    fun ex => case0.aliasing.distinct (Sum.inl.inj ex),case0.aliasing.co,
    t,send,land,pack,issue,applyAt,read,request,amount,pay,
    Nat.lt_of_lt_of_eq account.covered pay.sampled.symm,
    clear.oldAtPayment.1,clear.oldAtPayment.2,flow⟩

theorem relayClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload Independent.fits h first.1
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, CanonicalExecution z (Posting.now good) H Y ∧
        ∃ a b, Repetition z (Posting.now good) H Y a b ∧
          (∃ stop tick, PortRelay z (Posting.now good) H Y a stop tick) ∧
          ∃ x y, ExampleRelay z (Posting.now good) H Y x y := by
  obtain ⟨m,h,first,strong,_,answer,H0,Y0,g,a,b,again,x,y,old⟩ := recordedClient
  have full := canonicalExecution strong.fixed g
  exact ⟨m,h,first,answer,H0,Y0,full,a,b,again,full.ports 0 a,x,y,
    exampleRelay full.toSameExecution old⟩

#assert_proof_axioms exampleRelay
#assert_proof_axioms relayClient
#print axioms relayClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
