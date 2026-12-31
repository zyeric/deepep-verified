import O1Debit
import O1Streams
import BAllRows

/-! Extract the inputs of Chain.Channel.forward from the actual run.
All RDMA tickets, including misses for a reader and the final drain,
are captured. The upper bound is the receiver's sampled offer, not
the current wire tail. Times are unfiltered global attempt indices. -/
namespace Q1.Progress.Output.Port
open CommVerify.DeepEP.Normal
open Native.Joint (End Delivered Readout)
open N9.ForwarderBatch (State Step BatchBounds reached_invariant)
open Extra.Fifo (landed applied)
variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S} {n q : Nat}

structure Visit (v : Pair.Trace B) (c d : D) (s : S) (r : R) (q n send land : Nat) where
  inspect : Nat
  close : Nat
  report : Nat
  actual : Readout (v.channel c) d s r q n send land inspect close report

structure Packet (v : Pair.Trace B) (c d : D) (s : S) (n q : Nat) where
  token : Nat
  pack : Nat
  acquire : Nat
  mark : Nat
  send : Nat
  land : Nat
  history : Delivered B c (v.channel c) d s q n token pack acquire mark send land
  reader : ∀ r, Visit v c d s r q n send land

theorem capture (cold : v.state 0 = Pair.initial B) (done : End v n)
    (lt : q < (B.slice c).total d s) : Nonempty (Packet v c d s n q) := by
  obtain ⟨t,j,f,z,p,l,item⟩ := done.everyRow cold lt
  have atReader (r) : Nonempty (Visit v c d s r q n p l) := by
    obtain ⟨i,k,h,w⟩ := item.rows r
    exact ⟨i,k,h,w⟩
  exact ⟨t,j,f,z,p,l,item,fun r => Classical.choice (atReader r)⟩

namespace Packet
variable (x : Packet v c d s n q)
def tx : Chain.Send :=
  ⟨Native.cache (v.channel c) d s x.token (x.pack+1),x.pack,x.land⟩

def rx (r : R) : Chain.Stamp :=
  let t := x.reader r
  ⟨((v.channel c).owner d r t.inspect).rdmaTail s,t.inspect,t.report⟩

include x

theorem times (r) : x.pack < x.acquire ∧ x.acquire < x.mark ∧ x.mark < x.send ∧
    x.send < x.land ∧ x.land < (x.reader r).inspect ∧
    (x.reader r).inspect < (x.reader r).close ∧ (x.reader r).close < (x.reader r).report ∧
    (x.reader r).report < n :=
  ⟨x.history.install.order.1,x.history.install.order.2,x.history.before,(x.reader r).actual.path.clocks⟩

theorem upper (r) :
    q < (x.rx r).upper ∧ (x.rx r).upper ≤ landed (v.channel c) d s (x.rx r).inspect ∧
      landed (v.channel c) d s (x.rx r).inspect ≤ (B.slice c).total d s := by
  have before {a : Input} {y z : State}
      (reach : N9.ForwarderBatch.Reached (a.cfg d r) y)
      (step : Step (a.cfg d r) y (.inspect s q (q%4) ((a.cfg d r).mask s q)) z) :
      q < y.rdmaTail s := by
    cases step with
    | @inspect batch phase lt =>
      have bounds : BatchBounds y batch 0 := by
        simpa [State.batchBounds,phase] using (reached_invariant reach).bounds
      exact Nat.lt_of_lt_of_le lt bounds.fromTail
  have ok := ((v.channel c).sound (x.reader r).inspect).endp d r
  obtain ⟨_,_,_,_,_,ls,sr,bound,_⟩ :=
    Native.chain ((v.channel c).reached (x.reader r).inspect) d r s
  exact ⟨before ok.reached ((v.channel c).emitted (x.reader r).actual.path.inspect.2.2),
    ok.within s,Nat.le_trans ls (Nat.le_trans sr bound)⟩

theorem monotone {q'} (y : Packet v c d s n q') (le : q ≤ q') : x.land ≤ y.land := by
  apply Nat.le_of_not_gt
  intro lt
  have later := (y.reader 0).actual.path.covers.2
  have earlier := (x.reader 0).actual.path.covers.1
  have step : landed (v.channel c) d s (y.land+1) ≤ landed (v.channel c) d s x.land :=
    (((v.channel c).grows lt).link d s).published
  exact Nat.not_lt_of_ge (Nat.le_trans step (Nat.le_trans earlier le)) later

theorem afterOffer (r) {q'} (y : Packet v c d s n q') (lt : q' < (x.rx r).upper) :
    y.land < (x.rx r).inspect :=
  crosses (f := landed (v.channel c) d s) (fun _ _ le => (((v.channel c).grows le).link d s).published)
    (y.reader r).actual.path.covers (Nat.lt_of_lt_of_le lt (x.upper r).2.1)

theorem window : q < x.tx.head + 4 ∧ x.tx.head ≤ q := by
  have ticket := x.history.identity.ticket
  have pack := x.history.install.pack
  have hit := x.history.identity.hit
  have f := Native.frame ((v.channel c).reached x.pack) ((v.channel c).step x.pack)
  have room := ((f.packSite pack).2 d hit).1
  rw [ticket] at room
  refine ⟨room,?_⟩
  have t := x.times 0
  have hi := ((x.reader 0).actual.path.current (x.reader 0).inspect (Nat.le_refl _)
    (by omega)).1
  have step : applied (v.channel c) d s (x.pack+1) ≤
      applied (v.channel c) d s (x.reader 0).inspect :=
    (((v.channel c).grows (show x.pack+1 ≤ (x.reader 0).inspect by omega)).link d s).applied
  have bound := (((v.channel c).sound (x.pack+1)).tx s).cache d (Input.warp x.token)
  exact Nat.le_trans bound (Nat.le_trans step hi)

end Packet

#assert_proof_axioms capture
#assert_proof_axioms Packet.upper
#assert_proof_axioms Packet.afterOffer
#assert_proof_axioms Packet.window
end Q1.Progress.Output.Port
