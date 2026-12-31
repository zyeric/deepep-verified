import F2Nvl
import Window

namespace ForwardCredit.Nvl
open CommVerify N9.ForwarderBatch
open N9.Batching (Policy Ring push)

variable {cfg : Inputs} {s t : N9.ForwarderBatch.State} {e : Event} {b : Batch}

/-- Identify the dense NVL ordinal and derive the reservation test from
the actual pre-copy phase. This is not proof of receiver completion. -/
theorem room (run : N9.ForwarderBatch.Reached cfg s) (well : cfg.wellFormed)
    (phase : s.phase = .route b) :
    s.nvlTail = count cfg 0 s + count cfg 1 s ∧
    s.nvlTail = s.nvlPublished + b.sent ∧ b.sent < cfg.nvlChunk ∧
    s.nvlTail - s.nvlHead < cfg.nvlCapacity := by
  have inBatch := (reached_nvl_bounds run well.2.1).2
  simp only [phase] at inBatch
  have tail : s.nvlTail = s.nvlPublished + b.sent := inBatch.1.1
  have space : s.nvlPublished + cfg.nvlChunk ≤ cfg.nvlCapacity + s.nvlHead := inBatch.1.2
  have sent := inBatch.2
  have positive := well.2.1
  have enough := well.2.2.1
  exact ⟨total well run,tail,sent,
    RingCredit.batchRoom (tail:=s.nvlPublished) (reserved:=cfg.nvlChunk)
      (by omega) (by omega) (by omega)⟩

/-- The acknowledgement must describe this same reader/receiver and
allocation. If supplied, the cached sample may be arbitrarily stale. -/
theorem peerRoom (run : N9.ForwarderBatch.Reached cfg s) (well : cfg.wellFormed)
    (phase : s.phase = .route b) {head done q : Nat}
    (ack : s.nvlHead ≤ head) (completed : head ≤ done)
    (earlier : q < s.nvlTail) (slot : q % cfg.nvlCapacity = s.nvlTail % cfg.nvlCapacity) :
    q < done := RingCredit.retired earlier slot (room run well phase).2.2.2 ack completed

theorem reserved (run : N9.ForwarderBatch.Reached cfg s) (well : cfg.wellFormed)
    (phase : s.phase = .publish) :
    s.nvlPublished + cfg.nvlChunk ≤ cfg.nvlCapacity + s.nvlHead ∧
    s.nvlTail - s.nvlPublished ≤ cfg.nvlChunk := by
  cases run with
  | initial => contradiction
  | @step a _ prior act =>
    obtain ⟨op,edge⟩ := act
    cases edge with
    | @report k ph _ =>
      have nd := (reached_nvl_bounds prior well.2.1).2
      simp only [ph] at nd
      have tail : a.nvlTail = a.nvlPublished + k.sent := nd.1.1
      have size := nd.2.1
      exact ⟨nd.1.2,show a.nvlTail-a.nvlPublished ≤ cfg.nvlChunk by omega⟩
    | readNvlHead ph _ _ => simp [ph] at phase
    | poll => simp [State.polled] at phase; split at phase <;> contradiction
    | _ => contradiction

/-- Producer half of N9.Batching at one real publication, including
an empty hit set. Only the current ring cut, head observation and static
layout are required from the other side. -/
theorem send (run : N9.ForwarderBatch.Reached cfg s) (well : cfg.wellFormed)
    (phase : s.phase = .publish) (cap : cfg.nvlCapacity = 4) (chunk : cfg.nvlChunk = 2)
    (p : Policy) (c : Ring) (all : p.total = rows cfg) (signals : p.skipEmpty = false)
    (tail : c.tail = s.nvlPublished) (ack : s.nvlHead ≤ c.head) :
    let k := s.nvlTail - s.nvlPublished
    N9.Batching.Step p c (push p c k) ∧ (push p c k).tail = s.nvlTail ∧
      (push p c k).announcements = c.announcements + 1 := by
  intro k
  obtain ⟨space,size⟩ := reserved run well phase
  obtain ⟨_,lo,hi⟩ := published well run
  have eq : c.tail + k = s.nvlTail := by unfold k; omega
  exact ⟨.send ack (by omega) (by unfold k; omega) (by omega),
    eq,by simp [push,Policy.signal,signals]⟩

/-- The public tail advances by exactly the selected count in this
batch. A previous batch store alone cannot trigger this statement. -/
theorem publication {tail : Nat}
    (edge : N9.ForwarderBatch.Step cfg s (.publishNvl tail) t) :
    s.phase = .publish ∧ tail = s.nvlTail ∧ t.nvlPublished = tail := by
  cases edge with
  | publish phase => exact ⟨phase,rfl,rfl⟩

#assert_proof_axioms room
#assert_proof_axioms peerRoom
#assert_proof_axioms reserved
#assert_proof_axioms send
#assert_proof_axioms publication
end ForwardCredit.Nvl
