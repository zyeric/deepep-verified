import AMEarly

/-! One real row. The missing host event on a successful execution
coexists with the very store it will read, already in the prefix.
The reads below concern the full graph. No read value or edge is
ascribed to an inactive event in a restricted graph. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open Q1.Progress.Evening (Provider)
open CommVerify.DeepEP.Normal (F)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

section Device
variable {B : Launch} {v : Pair.Trace B} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {n m : Nat}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {d : D} {r : R} {s : S} {t j value : Nat} {f : F}

/-- The result is indexed by the requested row, even when the host
load is still masked out. Both loads read from the named live store. -/
def BackedCell (z : Supplied u fit h done) (n : Nat) (d : D) (r : R)
    (j : Nat) (f : F) (value : Nat) :=
  ∃ store fetch, W2.Full.prefixAt z n store ∧ z.observers.host d r j f ≠ fetch ∧
    EveningC.Read z.source.g.p z.source.g.x (z.observers.host d r j f) store value ∧
    EveningC.Read z.source.g.p z.source.g.x fetch store value

theorem backedCell (hit : Visible z n d r s t j f value) : BackedCell z n d r j f value := by
  obtain ⟨i,_,row,wr,val⟩ := hit
  obtain ⟨item,a,_,_,ev,_⟩ := byEvent z d r i
  let x : Direct.Row v d m := ⟨r,item,a⟩
  have address : item.row B d r = j := ev.mirror.fields.matched.2.2.2.2.trans row
  have sample : DHost.sample (z.observers.host d) x f = z.observers.host d r j f := by
    change z.observers.host d r (item.row B d r) f = _
    rw [address]
  obtain ⟨ne,_,_,dev,host,_⟩ := bothReads z x ev f
  have data : (u.bytes d).value x f = value := dev.stored.symm.trans val
  rw [sample] at ne host
  rw [data] at dev host
  exact ⟨_,_,(_root_.W2.Mask.wr.mp wr).1,ne,host,dev⟩

theorem pendingBefore (a : Early z n) : Online.packed v n = (n,.pending) := by
  have info := PrefixData.report u fit h.cold
  have off : ¬ v.Finished n := fun stop =>
    Nat.not_le_of_lt a.prior ((a.endpoint.progress.first.iff h.cold n).mpr stop)
  have wait := (info.waiting n).mpr
    ⟨(info.extend n).mpr (a.endpoint.progress.readings n),off⟩
  exact Prod.ext ((info.stops n).pending.mp wait).1 wait
end Device

namespace One
abbrev B := Probe.one
abbrev u := DLayout.seed B
abbrev fits := Probe.fastFits.fits
abbrev bad := Overlooked.run B

theorem left : LeftOnly B := by
  intro d r s t on
  apply Nat.lt_of_lt_of_le on.1
  rcases two s with h|h <;> subst s <;> decide +kernel

theorem x7 : specification u 0 0 0 0 0 (.x 7) 14 :=
  ⟨by decide +kernel,(DLayout.seedWord B 0 0 0 0 7).trans (by decide +kernel)⟩

theorem separation :
    wants B 0 0 0 0 ∧ u.Routed ∧ ReadsLegal bad ∧ SettledSamples bad ∧
    (∀ fuel, Online.packed bad fuel = (fuel,.pending)) ∧
    ∃ t, ∀ n, t ≤ n →
      timeline u bad rfl n 0 0 0 0 0 (.x 7) 14 ∧
      ∃ w m, ∃ ok : Provider w m, ∃ first : First w m,
        let z := W2.Rise.model u fits ok first.1
        Move bad w n 1 ∧ Success u fits w m ∧ Early z n ∧
        timeline u bad rfl = Visible z ∧ timeline u w ok.cold = Visible z ∧
        Online.packed w n = (n,.pending) ∧ Online.packed w m = (m,.accepted) ∧
        Visible z n 0 0 0 0 0 (.x 7) 14 ∧ BackedCell z n 0 0 0 (.x 7) 14 ∧
        ¬ W2.Full.prefixAt z n (z.observers.host 0 0 0 (.x 7)) ∧
        W2.Full.prefixAt z m (z.observers.host 0 0 0 (.x 7)) := by
  obtain ⟨legal,settled,_,wait,_,t,after⟩ := waitingFull u fits left
  refine ⟨Probe.sample.1,Probe.sample.2.1,legal,settled,wait,t,?_⟩
  intro n le
  obtain ⟨all,w,m,ok,first,step,win,a,lhs,rhs⟩ := after n le
  let z := W2.Rise.model u fits ok first.1
  have hit : Visible z n 0 0 0 0 0 (.x 7) 14 := by rw [a.all]; exact x7
  refine ⟨?_,w,m,ok,first,step,win,a,?_,?_,pendingBefore a,
    (a.endpoint.schedule m).1.mpr (Nat.le_refl _),hit,backedCell hit,
    fun before => Nat.not_le_of_lt a.prior ((a.gate n 0 0 0 (.x 7)).mp before),
    (a.gate m 0 0 0 (.x 7)).mpr (Nat.le_refl _)⟩
  · rw [all]; exact x7
  · exact lhs (_root_.W2.Stream.Posting.now bad)
      (EveningC.SerialCut.execution (_root_.W2.Stream.trace u.bytes (v := bad) rfl
        (_root_.W2.Stream.Posting.now bad))) (timelineExact (v := bad) u rfl)
  exact rhs (_root_.W2.Stream.Posting.now w)
    (EveningC.SerialCut.execution (_root_.W2.Stream.trace u.bytes ok.cold
      (_root_.W2.Stream.Posting.now w))) (timelineExact u ok.cold)

theorem impossible (test : (Nat → Table) → Prop) :
    ¬ ∀ v : Pair.Trace B, ∀ cold : v.state 0 = Pair.initial B,
      ReadsLegal v → SettledSamples v →
        (test (timeline u v cold) ↔ ∃ m, Success u fits v m) :=
  noTableTest u fits left test

#assert_proof_axioms left
#assert_proof_axioms x7
#assert_proof_axioms separation
#assert_proof_axioms impossible
#print axioms separation
#print axioms impossible
end One

#assert_proof_axioms backedCell
#assert_proof_axioms pendingBefore
end Q1.Progress.Output.Dispatch.Late.Night.AM
