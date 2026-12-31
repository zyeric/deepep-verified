import ECReuseProjection

/-! The abstract landing plane has a consistent execution. A read of
any true field separates the preceding write from all following active
writers in this projection. Use everyAccess at any generation distance. -/
namespace EveningC.Reuse.Projection
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (Time Schedule program execution prior)
open ForwardCredit (Use)

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S}
  {n i q t p j q' : Nat} {op : Use} {f : F} {a : Direct.Bytes B d}

theorem before (cold : v.state 0 = Pair.initial B)
    (touch : AtRead v d n c s r q op i f)
    (next : Reserved v d n c s q' t p) (old : q < q') (slot : q%4 = q'%4) : i < p := by
  rw [← next.ticket] at old slot
  obtain ⟨_,_,_,_,_,paid⟩ := wrap cold next.pack next.member old slot
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ie,_,ez,zk,kg,ga,al,lp,_⟩ :=
    everyAccess paid old slot touch.1
  omega

theorem ahead (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (touch : AtRead v d n c s r q op i f)
    (next : Reserved v d n c s q' t p) (old : q < q') (slot : q%4 = q'%4) :
    prior (schedule v n a) (.get c s r q op i f) (.put c s q' f) := by
  change SerialCut.lt (i,0) (stamp v d n (.put c s q' f))
  rw [putTime next]
  exact .inl (before cold touch next old slot)

theorem span (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (read : AtRead v d n c s r q op i f) :
    SerialCut.Span (schedule v n a) (.get c s r q op i f) := by
  have used : Used v d n c s q f := ⟨r,op,i,read⟩
  refine ⟨writes used,rfl,supply cold a read,?_⟩
  intro w type addr
  obtain ⟨k,⟨r',op',i',other⟩,slot,rfl⟩ :=
    classify (v := v) (d := d) (n := n) (q := q) (c := c) (s := s) (f := f) type addr
  rcases Nat.lt_trichotomy k q with lt|eq|gt
  · obtain ⟨_,_,now,_⟩ := read.1.reservation cold read.2.2.request read.2.1
    exact .inr (.inl (SerialCut.trans (supply cold a other)
      (ahead cold a other now lt slot.symm)))
  · subst k; exact .inl rfl
  · obtain ⟨_,_,next,_⟩ := other.1.reservation cold other.2.2.request other.2.1
    exact .inr (.inr (ahead cold a read next gt slot))

theorem valid (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Direct.Bytes B d) :
    SerialCut.Valid (schedule v n a) := by
  constructor
  · intro e read
    change mode v d n e = .read at read
    cases e with
    | port => contradiction
    | put => rw [mode] at read; split at read <;> contradiction
    | get c s r q op i f =>
      rw [mode] at read
      split at read
      · rename_i touch
        exact span cold a touch
      · contradiction
  intro e write
  change mode v d n e = .write at write
  cases e with
  | port => contradiction
  | get => rw [mode] at write; split at write <;> contradiction
  | put c s q f =>
    rw [mode] at write
    split at write
    · rename_i used
      obtain ⟨r,op,i,read⟩ := used
      exact ⟨.get c s r q op i f,reads read,rfl⟩
    · contradiction

theorem consistent (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Direct.Bytes B d) :
    Consistent (program (schedule v n a)) (execution (schedule v n a)) :=
  SerialCut.consistent (valid cold n a)

/-- Same map and graph for every pre-cut operation, also under any other
consistent execution of this stronger program. -/
theorem forces (cold : v.state 0 = Pair.initial B) {X : Execution Op Nat}
    (ok : Consistent (program (schedule v n a)) X)
    (read : AtRead v d n c s r q op i f) :
    X.readsFrom (.get c s r q op i f) = .put c s q f ∧
    ∃ t p, Reserved v d n c s q t p ∧ p < i ∧
      X.readValue (.get c s r q op i f) = packet a c s t f := by
  obtain ⟨t,p,pack,lt⟩ := read.1.reservation cold read.2.2.request read.2.1
  have bridge := handover cold n a X
  have id : Native.Joint.Token B c d s t q := Native.Joint.token pack.member pack.ticket
  exact ⟨bridge.current (layout cold n a) cold ok read.1 read.2.1 read.2.2,
    t,p,pack,lt,bridge.word (layout cold n a) cold ok (data v n a) read.1 read.2.1 read.2.2 id⟩

/-- The original consumed map is aligned on every one of its RDMA
loads. Coverage of all projected stores by consumed rows is separate. -/
theorem aligned (cold : v.state 0 = Pair.initial B) {X : Execution Op Nat}
    (ok : Consistent (program (schedule v n a)) X) (x : Direct.Row v d n) (f : F) :
    X.readsFrom ((mapping v d n).read x (.rdma f)) = (mapping v d n).writer x (.rdma f) :=
  (handover cold n a X).consumed (layout cold n a) cold ok x f rfl

#assert_proof_axioms before
#assert_proof_axioms valid
#assert_proof_axioms consistent
#assert_proof_axioms forces
#assert_proof_axioms aligned
#print axioms consistent
#print axioms forces
end EveningC.Reuse.Projection
