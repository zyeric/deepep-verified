import O1Retention

/-! Reconcile the receive-side line with the scan/drop/credit ballot
that protects the older generation. In particular, an equality of
ticket values alone is not used as a physical read-from edge. -/
namespace Q1.Progress.Output
open Native.Joint (Ballot Occurrence atClose atInspect atCopy)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S}
  {q j b i w p l f total grant send land check last report vote : Nat}

theorem Path.ballot (h : Path u d r s q j b i w p l f)
    (bill : Ballot u d s r q total grant send land check last report vote) :
    b = check ∧ w = last ∧ Native.Copies u d r s i q ∧
    Native.Waits u d r s w q ∧ w < report ∧ report < vote ∧ vote < grant := by
  have ins := Occurrence.unique ⟨_,h.inspect,.inspect _ _⟩ (atInspect bill.path.inspect)
  have endAt := Occurrence.unique ⟨_,h.wait,.wait⟩ (atClose bill.path.route)
  rcases bill.path.route with ⟨off,_⟩ | ⟨_,cl,_,_,copy,wait⟩
  · exact (Bool.false_ne_true (off.symm.trans h.copy.hit)).elim
  have ix := Occurrence.unique ⟨_,h.copy.event,.copy _⟩ (atCopy copy)
  subst cl last
  exact ⟨ins,rfl,copy,wait,bill.path.clocks.2.2.2.1,bill.decision⟩

theorem WirePath.ballot (h : WirePath u d s q i j)
    (bill : Ballot u d s r q total grant send land check last report vote) :
    i = send ∧ j = land :=
  h.unique ⟨bill.path.endpoint,bill.path.submit,bill.path.clocks.1,bill.path.covers,bill.path.post⟩

variable {B : Launch} {v : Pair.Trace B} {e : Item} {x : Clocks} {n : Nat}

theorem Line.ballot (h : Line v d r n e x)
    (bill : Ballot (v.channel e.point.channel) d e.source r e.ticket total grant
      send land check last report vote) :
    x.send = send ∧ x.land = land ∧ x.inspect = check ∧ x.wait = last ∧
      Native.Copies (v.channel e.point.channel) d r e.source x.copy e.ticket ∧
      Native.Waits (v.channel e.point.channel) d r e.source x.wait e.ticket ∧
      x.wait < report ∧ report < vote ∧ vote < grant :=
  ⟨(h.wire.ballot bill).1,(h.wire.ballot bill).2,h.path.ballot bill⟩

#assert_proof_axioms Line.ballot
#print axioms Line.ballot
end Q1.Progress.Output
