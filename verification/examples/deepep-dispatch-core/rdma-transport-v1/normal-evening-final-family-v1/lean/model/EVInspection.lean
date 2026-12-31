import EVRelease
import EVClient

/-! An input-keyed customer and a concrete reused slot. Numeric
identity is recovered before any use of an equal-valued result. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

theorem inspectEntry (g : Resolved z p H Y) (d : D) (r : R) (s : S) (t j : Nat) :
    (Output.keys B d r)[j]? = some (s,t) ↔
      ∃ x : Visit v d m, x.row.r = r ∧ originKey x = (s,t) ∧ number x = j ∧
        Inspected z p H Y x ∧
        (∀ y : Visit v d m, y.row.r = r → (originKey y = (s,t) ∨ number y = j) → y = x) ∧
        ∀ f, reconstruct z p Y x f = outputWord u d r s t f := by
  constructor
  · intro hit
    obtain ⟨x,rank,key,pos,_,one,_⟩ := (entry_iff g.toRealized _).mpr hit
    refine ⟨x,rank,key,pos,inspect g x,one,?_⟩
    intro f
    have value := rebuilt x g.recorded f
    unfold resultWord at value
    rw [rank,key] at value
    exact value
  rintro ⟨x,rank,key,pos,ok,_⟩
  exact (g.rows.indexed d r s t j).mpr ⟨x,rank,key,pos,ok.row⟩

theorem inspectQuery (g : Resolved z p H Y) (d : D) (r : R) (s : S) (t : Nat) :
    wants B d r s t ↔
    ∃ x : Visit v d m, x.row.r = r ∧ originKey x = (s,t) ∧ Inspected z p H Y x ∧
      ∀ f, Lookup.answer z.observers d r s t f = some (reconstruct z p Y x f) := by
  constructor
  · intro yes
    obtain ⟨x,rank,key,_⟩ := (g.rows.requested d r s t).mp yes
    have proof := inspect g x
    refine ⟨x,rank,key,proof,?_⟩
    intro f
    have read := (proof.result f).2.2.1
    rw [rank,key] at read
    exact read
  rintro ⟨x,rank,key,ok,_⟩
  exact (g.rows.requested d r s t).mpr ⟨x,rank,key,ok.row⟩

open Independent (good fits)
local notation "p0" => Posting.now good
local notation "input0" => Independent.payload

theorem inspectClient :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model input0 fits h first.1
      Outcome input0 fits good m ∧
      ∃ H Y, Resolved z p0 H Y ∧
        ∃ a b, Repetition z p0 H Y a b ∧ Inspected z p0 H Y a ∧ Inspected z p0 H Y b ∧
          ExchangeRejected z p0 H Y a b .domain 0 ∧
          BytePath z p0 H Y b 1575 ∧ ¬ BytePath z p0 H Y b 1576 ∧
          reconstruct z p0 Y b .domain = 0 ∧
          ∃ x y, Settled z p0 H Y x y ∧
            ∃ t send land i close report pack issue applyAt read request amount,
              Billed z p0 H Y 0 1 0 4 y t send land i close report pack issue applyAt read request amount ∧
              b.clock.pack = pack ∧ b.clock.send = send ∧ b.clock.land = land ∧
              0 < amount := by
  obtain ⟨m,h0,first,line,_,_,H0,Y0,r,a,b,again,exchange,x,y,paid,_,_,_,_,
    t,send,land,i,close,report,pack,issue,applyAt,read,request,amount,bill,pb,sb,lb,pos,_⟩ := wrappedClient
  have g := resolve r
  have ok := inspect g b
  have val := (ok.result .domain).1
  have eq : resultWord input0 b .domain = 0 := congrArg Fin.val again.second.sender
  exact ⟨m,h0,first,resultOfTimeline input0 fits line,H0,Y0,g,a,b,again,inspect g a,ok,exchange,
    (ok.bytes 1575).mpr (by decide),fun bad => (by decide : ¬ (1576 : Nat) < 1576)
      ((ok.bytes 1576).mp bad),val.trans eq,x,y,paid,t,send,land,i,close,report,pack,
      issue,applyAt,read,request,amount,bill,pb,sb,lb,pos⟩

#assert_proof_axioms inspectEntry
#assert_proof_axioms inspectQuery
#assert_proof_axioms inspectClient
#print axioms inspectClient
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
