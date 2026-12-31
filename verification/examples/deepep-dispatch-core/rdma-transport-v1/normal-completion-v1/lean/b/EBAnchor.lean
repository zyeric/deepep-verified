import EBTime
import EBSpec
import EBFinish
import O1Forward

/-! The measured inspect/copy/fullWait/post/read/finish clocks are
those on one and the same actual row. Selection order is established
separately by the vote journal, before using any channel execution. -/
namespace Q1.Progress.Output.Evening.Time
open CommVerify.DeepEP.Normal
open Extra.Fifo (Cross)
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d c : D} {a : Safe.Plan}

def Packets (v : Pair.Trace B) (n : Nat) (d : D) (a : Safe.Plan) :=
  ∀ c s (i : (a.chan c).T s), ∃ y : Port.Packet v c d s n i.val,
    (a.chan c).tx s i = y.tx ∧ ∀ r, (a.chan c).rx r s i = y.rx r

def Stops (v : Pair.Trace B) (n : Nat) (d : D) (a : Safe.Plan) :=
  ∀ c r, (a.q c r).stop = Receive.stop (v.channel c) d r n

theorem anchored (aligned : ∀ r, Bridge.Aligned v n d a r)
    (pack : Packets v n d a) (stop : Stops v n d a) (c : D) :
    Anchored v n d a c (clock (v.channel c) d (a.chan c)) := by
  intro r j
  obtain ⟨⟨⟨e,i⟩,s,q,t,g⟩,actual,h,_⟩ := (aligned r).backward ⟨c,j⟩
  have ch : e = c := h.1
  have pos : i = j.val := h.2.1
  subst e i
  obtain ⟨k,path⟩ := line (aligned r).cold actual
  have selected : (a.chan c).selectedAt r j = (s,q) := h.2.2.1
  have inside := ((a.valid c).route r).position j
  change let z := (a.chan c).selectedAt r j
         z.2 < ((a.chan c).p z.1).length ∧ _ at inside
  rw [selected] at inside
  let index : (a.chan c).T s := ⟨q,inside.1⟩
  obtain ⟨y,_,look⟩ := pack c s index
  have eq : (a.chan c).stamp r j = y.rx r := by
    unfold Chain.Channel.stamp
    rw [selected]
    exact look r
  obtain ⟨_,_,_,_,_,_,atI,_,paid,_⟩ := Port.coincide path y
  obtain ⟨serve,last,done⟩ := marks selected path.path.copy path.path.waitCross
  refine ⟨_,k,actual,h,path,(congrArg Chain.Stamp.inspect eq).trans atI,serve,last,done,?_,?_⟩
  · rw [Chain.Channel.paid,eq]; exact paid
  · rw [Q.batch,stop]; exact Receive.atFinish path.ended path.path.finish

variable {tm : (a.chan c).Clock}

theorem order (h : Anchored v n d a c tm) (r) (j : (a.q c r).I) :
    ∃ s q, Copy (v.channel c) d r s q j.val (tm.last r j) ∧
      Cross (closed (v.channel c) d r s) (tm.done r j) q ∧
      tm.last r j < tm.done r j ∧ tm.done r j < (a.chan c).paid r j := by
  obtain ⟨⟨⟨e,i⟩,s,q,t,g⟩,k,_,m,path,_,_,last,done,paid,_⟩ := h r j
  have ch : e = c := m.1
  have pos : i = j.val := m.2.1
  subst e i
  rw [last,done]
  exact ⟨s,q,path.path.copy,path.path.waitCross,path.path.order.2.1,paid⟩

theorem timed (h : Anchored v n d a c (clock (v.channel c) d (a.chan c))) (r) :
    (clock (v.channel c) d (a.chan c)).Timed c r := by
  let t := clock (v.channel c) d (a.chan c)
  apply Q.Tma.Forward.timed (a.q c r) (t.last r) (t.done r) ((a.chan c).paid r) _ _ _
    (fun _ => false)
  · intro j
    obtain ⟨_,_,_,_,lt,_⟩ := order h r j
    exact lt
  · intro j
    obtain ⟨_,_,_,_,_,lt⟩ := order h r j
    exact lt
  · intro i j adj
    obtain ⟨_,_,first,wait,_⟩ := order h r i
    obtain ⟨_,_,second,_⟩ := order h r j
    exact separated first wait second (by omega)

#assert_proof_axioms anchored
#assert_proof_axioms timed
#print axioms anchored
#print axioms timed
end Q1.Progress.Output.Evening.Time
