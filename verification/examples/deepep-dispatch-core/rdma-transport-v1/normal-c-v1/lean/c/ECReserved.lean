import ECTailJoin
import ECReuseTerminal

/-! Charge every packed word at its admission tick, even when no
reader has reached it. This is an abstract strengthened schedule, not
a claim that a destination is already visible on admission. -/
namespace EveningC.Reuse.Projection
open Q1.Progress Q1.Progress.Output
open CommVerify.DeepEP.Normal (F)
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (Tail Extra program)
open scoped Classical

variable {B : Launch} {v : Pair.Trace B} {c d : D} {r : R} {s : S}
  {n i q k t p : Nat} {f : F}

theorem earlierUsed (cold : v.state 0 = Pair.initial B) (paid : HasPack v d n c s k)
    (old : q < k) (slot : q%4 = k%4) (f : F) : Used v d n c s q f := by
  obtain ⟨t,p,h⟩ := paid
  rw [← h.ticket] at old slot
  obtain ⟨g,_,_,_,_,pay⟩ := wrap cold h.pack h.member old slot
  obtain ⟨_,_,_,_,_,_,_,prev⟩ := pay.earlier q old slot
  obtain ⟨r,_,j,_,_,_,_,copy,_,_,_,je,er,rk,kg⟩ := oldPayload prev
  have time := pay.bill.actual.clocks
  have prior := pay.bill.actual.cover.before
  have cutoff := h.before
  exact ⟨r,.copy,j,.copy copy.event,by omega,.inl rfl⟩

noncomputable def active (v : Pair.Trace B) (d : D) (n : Nat) :
    Op → CommVerify.EventGraph.Access
  | .put c s q _ => if HasPack v d n c s q then .write else .other
  | .get c s r q op i f => mode v d n (.get c s r q op i f)
  | .port _ => .other

theorem put_iff : active v d n (.put c s q f) = .write ↔ HasPack v d n c s q := by
  simp [active]

theorem allPacked {w : Op} (wr : active v d n w = .write)
    (loc : address w = .rdma c s (q%4) f) :
    ∃ k t p, Reserved v d n c s k t p ∧ q%4 = k%4 ∧ w = .put c s k f := by
  cases w with
  | port => contradiction
  | get =>
    simp only [active,mode] at wr
    split at wr <;> contradiction
  | put _ _ k _ =>
    rw [address] at loc
    obtain ⟨rfl,rfl,slot,rfl⟩ := Direct.Cell.rdma.inj loc
    obtain ⟨t,p,h⟩ := put_iff.mp wr
    exact ⟨k,t,p,h,slot.symm,rfl⟩

theorem enlarged (cold : v.state 0 = Pair.initial B) (n : Nat) (a : Direct.Bytes B d) :
    Tail (schedule v n a) (active v d n) := by
  constructor
  · exact valid cold n a
  · intro op
    cases op with
    | put =>
      simp only [active,schedule,mode]
      split <;> split <;> simp
    | get | port => exact Iff.rfl
  · intro op
    cases op with
    | get | port => exact id
    | put =>
      intro h
      simp [schedule,mode] at h
      exact put_iff.mpr (usedPack cold h)
  · intro i j w z loc
    cases i with
    | port => exact False.elim (w.2 w.1)
    | get => exact False.elim (w.2 w.1)
    | put c s q f =>
      have now := put_iff.mp w.1
      obtain ⟨k,t,p,pack,slot,rfl⟩ :=
        allPacked (q := q) (c := c) (s := s) (f := f) z.1 loc.symm
      rcases Nat.lt_trichotomy q k with lt|eq|gt
      · exact False.elim (w.2 (writes (earlierUsed cold ⟨t,p,pack⟩ lt slot f)))
      · rw [eq]
      · exact False.elim (z.2 (writes (earlierUsed cold now gt slot.symm f)))
  intro i j rd z loc
  cases i with
  | port => contradiction
  | put =>
    simp only [schedule,mode] at rd
    split at rd <;> contradiction
  | get c s r q op i f =>
    have h : AtRead v d n c s r q op i f := by simpa [schedule,mode] using rd
    obtain ⟨k,t,p,pack,slot,rfl⟩ :=
      allPacked (q := q) (c := c) (s := s) (f := f) z.1 loc
    have used : Used v d n c s q f := ⟨r,op,i,h⟩
    rcases Nat.lt_trichotomy k q with lt|eq|gt
    · exact False.elim (z.2 (writes (earlierUsed cold (usedPack cold used) lt slot.symm f)))
    · subst k; exact False.elim (z.2 (writes used))
    exact ahead cold a h pack gt slot

theorem terminalExact (cold : v.state 0 = Pair.initial B) (done : Done v n) :
    active v d n = mode v d n := by
  funext e
  cases e with
  | put => simp only [active,mode,terminalField cold done]
  | get | port => rfl

theorem packetValue (a : Direct.Bytes B d)
    (h : Reserved v d n c s q t p) (f : F) :
    value v n a (.put c s q f) = packet a c s t f := by
  have chosen : HasPack v d n c s q := ⟨t,p,h⟩
  rw [value,dite_eq_left chosen]
  have proof := chosen.choose_spec.choose_spec
  rw [ticketUnique proof.member h.member (proof.ticket.trans h.ticket.symm)]

#assert_proof_axioms earlierUsed
#assert_proof_axioms allPacked
#assert_proof_axioms enlarged
#assert_proof_axioms terminalExact
#assert_proof_axioms packetValue
#print axioms enlarged
#print axioms terminalExact
end EveningC.Reuse.Projection
