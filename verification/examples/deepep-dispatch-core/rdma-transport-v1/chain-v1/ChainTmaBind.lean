import ChainTma
import ChainWalk
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace CommVerify.DeepEP.Normal

namespace Q.Tma
namespace ForwardAt
variable {q : Q} {src read complete reported : q.I → Nat}

theorem atSource (f : ForwardAt q src read complete reported) (j : q.I) (b : Fin 1584) :
    ∃ r : Trace q 1584, r.Good ∧ b ∈ r.serviced j ∧
      (r.incoming j).source + b.val = src j + b.val ∧
      (r.outgoing j).copy.destination + b.val = inputBase q j + b.val ∧
      (r.incoming j).ordinal = j.val ∧ (r.outgoing j).copy.ordinal = j.val ∧
      (∀ l, r.observed l j = j.val) ∧ read j < reported j := by
  have lt := f.forward.before j
  obtain ⟨r,_,_,p,_,pos⟩ := f
  obtain ⟨x,_,y,_⟩ := p.good.generation j 0
  exact ⟨r,p.good,(p.good.transaction j).2.2.1 b,congrArg (·+b.val) (pos j).1,
    congrArg (·+b.val) (pos j).2.2,x,y,fun l => (p.good.generation j l).2.1,lt⟩

theorem witnessFor (q : Q) (src read complete reported : q.I → Nat)
    (a : ∀ j, read j < complete j) (b : ∀ j, complete j < reported j)
    (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j)
    (early : Nat → Bool) : ForwardAt q src read complete reported :=
  Forward.witnessAt q read complete reported a b next early src

theorem witness (q : Q) (src read complete reported : q.I → Nat)
    (a : ∀ j, read j < complete j) (b : ∀ j, complete j < reported j)
    (next : ∀ i j : q.I, i.val+1=j.val → complete i < read j) :
    ForwardAt q src read complete reported := witnessFor q src read complete reported a b next
      (fun _ => false)
end ForwardAt

theorem nvlBytes {q : Q} (z : Port) (j : q.I) (b : Fin 1584) :
    1584*(z.index*q.capacity) + inputBase q j + b.val = z.slot j + b.val := by
  unfold inputBase Port.slot
  rw [Nat.add_mul,Nat.mul_comm 1584,Nat.mul_comm 1584]

#assert_proof_axioms ForwardAt.atSource
#assert_proof_axioms ForwardAt.witnessFor
#assert_proof_axioms nvlBytes
end Q.Tma

namespace Chain.Walk

-- SymBuffer<uint8_t,true> places the two send channels before the two
-- receive channels. Each channel has two domains with cap records each.
def arena (ch : Fin 2) (s : D) := 2*(2+ch.val)+s.val
def offset (ch : Fin 2) (cap : Nat) (s : D) (i : Nat) := 1584*(arena ch s*cap+i%cap)
def source (u : Walk) (p : Streams) (r : Reader) (ch : Fin 2) (cap : Nat) (j : u.q.I) :=
  let x := u.pos p r j
  offset ch cap x.1 x.2

theorem byteRange (ch : Fin 2) (s : D) (i cap : Nat) (pos : 0<cap) (b : Fin 1584) :
    1584*(4*cap) ≤ offset ch cap s i + b.val ∧
      offset ch cap s i + b.val < 1584*(8*cap) := by
  have lo := Nat.mul_le_mul_right cap (show 4 ≤ arena ch s by unfold arena;omega)
  have hi := Nat.mul_le_mul_right cap (show arena ch s+1 ≤ 8 by unfold arena;omega)
  rw [Nat.succ_mul] at hi
  have := Nat.mod_lt i pos
  unfold offset
  omega

theorem aliases (ch ch' : Fin 2) (s t : D) (i j cap : Nat) (pos : 0<cap) (b d : Fin 1584) :
    offset ch cap s i + b.val = offset ch' cap t j + d.val ↔
      ch=ch' ∧ s=t ∧ i%cap=j%cap ∧ b=d := by
  constructor
  · intro eq
    have li := Nat.mod_lt i pos
    have lj := Nat.mod_lt j pos
    unfold offset at eq
    have same : arena ch s=arena ch' t := by
      rcases Nat.lt_trichotomy (arena ch s) (arena ch' t) with l|e|g
      · have := Nat.mul_le_mul_right cap l
        rw [Nat.succ_mul] at this;omega
      · exact e
      · have := Nat.mul_le_mul_right cap g
        rw [Nat.succ_mul] at this;omega
    rw [same] at eq
    unfold arena at same
    exact ⟨Fin.ext (by omega),Fin.ext (by omega),by omega,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl,h,rfl⟩
    rw [offset,offset,h]

variable {u : Walk} {p : Streams} {r : Reader}
theorem Valid.distinct (h : u.Valid p r) (i j : u.q.I) (eq : u.pos p r i=u.pos p r j) : i=j := by
  obtain ⟨_,_,si,ti⟩ := h.position i
  obtain ⟨_,_,sj,tj⟩ := h.position j
  rw [eq] at si ti
  exact (Q.Record.valid h.sample.1).route.unique _ _ (si.symm.trans sj) (.inl (ti.symm.trans tj))

theorem Valid.transaction (h : u.Valid p r) (ch : Fin 2) (cap : Nat)
    {read complete reported : u.q.I → Nat}
    (f : Q.Tma.ForwardAt u.q (u.source p r ch cap) read complete reported)
    (s : D) (i : Nat) (b : Fin 1584) :
    i < (p s).length ∧ (get p s i).mask.testBit r.val = true ↔
    ∃ j : u.q.I, u.pos p r j=(s,i) ∧
      (∀ k : u.q.I, u.pos p r k=(s,i) → k=j) ∧ read j < reported j ∧
      ∃ a : Q.Tma.Trace u.q 1584, a.Good ∧ b ∈ a.serviced j ∧
        (a.incoming j).source + b.val = offset ch cap s i + b.val ∧
        (a.outgoing j).copy.destination + b.val = Q.Tma.inputBase u.q j + b.val ∧
        ∀ l, a.observed l j = j.val := by
  rw [h.issued]
  constructor
  · rintro ⟨j,eq⟩
    obtain ⟨a,g,mem,src,dst,_,_,ord,lt⟩ := f.atSource j b
    simp only [source,eq] at src
    exact ⟨j,eq,fun k same => h.distinct k j (same.trans eq.symm),lt,a,g,mem,src,dst,ord⟩
  · rintro ⟨j,eq,_⟩;exact ⟨j,eq⟩

#assert_proof_axioms aliases
#assert_proof_axioms byteRange
#assert_proof_axioms Valid.transaction
end Chain.Walk
end CommVerify.DeepEP.Normal
