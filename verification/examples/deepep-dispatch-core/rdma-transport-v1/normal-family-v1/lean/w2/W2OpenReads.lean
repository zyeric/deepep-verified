import W2OpenLanding

/-!
For every later reservation of the same slot, match all demanded older
reader actions at their original ticks. Waiting is an endpoint, not
another memory read. Include the cut just before the later reservation.
-/
namespace W2.Open.Landing
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut EveningC.Reuse EveningC.Reuse.Projection
open ForwardCredit (Need Use)

variable {B : Launch} {v : Pair.Trace B} {d c : D} {s : S} {r : R}
  {n m q k t p i : Nat} {a : Direct.Bytes B d} {f : F} {op : Use}

/-- A control event for a protected generation is required exactly
when it occurs in the past of the overwriting pack. This includes wait. -/
theorem protectedAt (cold : v.state 0 = Pair.initial B)
    (next : Reserved v d n c s k t p) (old : q < k) (slot : q%4 = k%4)
    (r : R) (op : Use) :
    Need (CreditBridge.spec (B.slice c) c d s) r q op ↔
      ∃ i, Access (v.channel c) d s r q op i ∧ i < p ∧
        ∀ j, Access (v.channel c) d s r q op j → j = i := by
  rw [← next.ticket] at old slot
  obtain ⟨g,_,_,_,_,pay⟩ := wrap cold next.pack next.member old slot
  obtain ⟨_,_,_,_,_,_,_,prev⟩ := pay.earlier q old slot
  obtain ⟨_,_,_,_,row⟩ := prev.rows r
  constructor
  · intro demand
    obtain ⟨i,_,iz,hit,only⟩ := (needed row.path c op).mp demand
    have votes := row.decision
    have ga := pay.bill.actual.cover.before
    have times := pay.bill.actual.clocks
    exact ⟨i,Access.canonical hit,by omega,only⟩
  rintro ⟨_,seen,_⟩
  exact seen.demand row.path c

/-- The same source ticket and value at all later cuts, under any
consistent execution of each of the strengthened finite programs. -/
theorem readAt (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (act : Access (v.channel c) d s r q op i) (field : ReadsWord op f) :
    ∃ u j, Reserved v d i c s q u j ∧
      ∀ m, i < m → ∀ X, Consistent (program (slice v a m)) X →
        (slice v a m).access (.get c s r q op i f) = .read ∧
        X.readsFrom (.get c s r q op i f) = .put c s q f ∧
        X.readValue (.get c s r q op i f) = packet a c s u f := by
  obtain ⟨u,j,h,lt⟩ := act.reservation cold field.request (Nat.lt_succ_self _)
  refine ⟨u,j,⟨lt,h.pack,h.member,h.ticket⟩,?_⟩
  intro m inside X ok
  have seen : (slice v a m).access (.get c s r q op i f) = .read :=
    readingAt.mpr ⟨act,inside,field⟩
  have activePack : Reserved v d m c s q u j :=
    ⟨Nat.lt_trans lt inside,h.pack,h.member,h.ticket⟩
  obtain ⟨src,val⟩ := ((projects cold a).finite m).fixed ok seen
  exact ⟨seen,src,val.trans (packetValue a activePack f)⟩

/-- Precise word-level test, retaining inspection on a miss and copying
the mask a second time on a hit. No action is inferred from a row list. -/
theorem necessaryReads (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (next : Reserved v d n c s k t p) (old : q < k) (slot : q%4 = k%4)
    (r : R) (op : Use) (f : F) :
    Need (CreditBridge.spec (B.slice c) c d s) r q op ∧ ReadsWord op f ↔
      ∃ i, (slice v a p).access (.get c s r q op i f) = .read ∧
        (∀ j, Access (v.channel c) d s r q op j → j = i) ∧
        ∀ m, p < m → ∀ X, Consistent (program (slice v a m)) X →
          X.readsFrom (.get c s r q op i f) = .put c s q f ∧
          X.cause (.get c s r q op i f) (.put c s k f) ∧
          X.readsFrom (.get c s r q op i f) ≠ .put c s k f := by
  rw [protectedAt cold next old slot]
  constructor
  · rintro ⟨⟨i,act,early,only⟩,field⟩
    have seen : (slice v a p).access (.get c s r q op i f) = .read :=
      readingAt.mpr ⟨act,early,field⟩
    refine ⟨i,seen,only,?_⟩
    intro m late X ok
    have new : (slice v a m).access (.put c s k f) = .write :=
      writingAt.mpr ((present next m).mpr late)
    have absent := (uncovered cold a next f).2.1
    obtain ⟨_,_,_,fixed⟩ := readAt cold a act field
    exact ⟨(fixed m (Nat.lt_trans early late) X ok).2.1,(added cold a seen absent new).2 X ok⟩
  rintro ⟨i,rd,only,_⟩
  obtain ⟨act,lt,field⟩ := readingAt.mp rd
  exact ⟨⟨i,act,lt,only⟩,field⟩

/-- No retained reader can use the new write at admission itself.
This quantifies over the entire event type, not only named result rows. -/
theorem noReader (cold : v.state 0 = Pair.initial B) (a : Direct.Bytes B d)
    (next : Reserved v d n c s k t p) (f : F) {X : Execution Op Nat}
    (ok : Consistent (program (slice v a (p+1))) X) :
    ∀ z, (slice v a (p+1)).access z = .read → X.readsFrom z ≠ .put c s k f := by
  intro z rd hit
  have eq : source z = .put c s k f :=
    (((projects cold a).finite (p+1)).fixed ok rd).1.symm.trans hit
  cases z with
  | port => contradiction
  | put cc ss qq ff =>
    change active v d (p+1) (.put cc ss qq ff) = .read at rd
    rw [active] at rd
    split at rd <;> contradiction
  | get c' s' r' q' op' i' f' =>
    rw [source] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Op.put.inj eq
    exact (uncovered cold a next _).2.2.1 ⟨r',op',i',readingAt.mp rd⟩

#assert_proof_axioms protectedAt
#assert_proof_axioms readAt
#assert_proof_axioms necessaryReads
#assert_proof_axioms noReader
#print axioms necessaryReads
end W2.Open.Landing
