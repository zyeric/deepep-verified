import O1Events
import O1Receive

/-! Half-open ranges for both publication and receiver attempts.
Only the per-source RDMA ticket q and the *merged* NVL ticket j are
per row. Publication and completion clocks may be shared by many rows. -/
namespace Q1.Progress.Output
open Extra.Fifo (Cross once)
variable {a : Input} {u : Run a} {d : D} {r : R} {s : S} {i j q b k p l f n : Nat}

structure Path (u : Run a) (d : D) (r : R) (s : S) (q j b i k p l f : Nat) : Prop where
  inspected : Cross (seen u d r s) b q
  inspect : u.event d r b = some (.inspect s q (q%4) ((a.cfg d r).mask s q))
  copy : Copy u d r s q j i
  waitCross : Cross (closed u d r s) k q
  wait : u.event d r k = some (.fullWait s q)
  publish : Cross (posted u d r) p j
  releaseEvent : u.event d r p = some (.publishNvl (issued u d r p))
  receive : Start u d r l (taken u d r (f+1))
  held : ∀ h, l < h → h ≤ f → pending u d r h = some (taken u d r (f+1)) ∧
    taken u d r h = taken u d r l
  finish : Cross (taken u d r) f j
  finishSite : u.site f = .finishRead d r
  cleared : pending u d r (f+1) = none
  order : b < i ∧ i < k ∧ k < p ∧ p < l ∧ l < f

theorem path (cold : u.state 0 = World.initial a) (lt : j < taken u d r n) :
    ∃ s q b i k p l f, f < n ∧ Path u d r s q j b i k p l f := by
  have start : taken u d r 0 = 0 := by rw [taken,cold]; rfl
  obtain ⟨f,fn,finish⟩ := Extra.Fifo.find start lt
  obtain ⟨site,active,clear⟩ := takenAt finish
  obtain ⟨l,lf,load,held⟩ := earlierRequest cold active
  have lim : j < posted u d r l := Nat.lt_of_lt_of_le finish.2
    (Nat.le_trans (Nat.le_of_eq load.value) (Nat.min_le_right _ _))
  have init : posted u d r 0 = 0 := by rw [posted,Run.owner,cold]; rfl
  obtain ⟨p,pl,pub⟩ := Extra.Fifo.find init lim
  obtain ⟨release,_,tail⟩ := postedAt pub
  obtain ⟨i,s,q,_,copy⟩ := copyOfIssued cold (Nat.lt_of_lt_of_eq pub.2 tail)
  obtain ⟨b,bi,ins,inspect⟩ := copy.inspect cold
  obtain ⟨k,ik,kp,waitCross,wait⟩ := copy.waited cold pub
  exact ⟨s,q,b,i,k,p,l,f,fn,ins,inspect,copy,waitCross,wait,pub,release,load,held,
    finish,site,clear,bi,ik,kp,pl,lf⟩

namespace Path
variable (h : Path u d r s q j b i k p l f)
include h
theorem unique {s' q' b' i' k' p' l' f'} (z : Path u d r s' q' j b' i' k' p' l' f') :
    s = s' ∧ q = q' ∧ b = b' ∧ i = i' ∧ k = k' ∧ p = p' ∧ l = l' ∧ f = f' := by
  obtain ⟨rfl,rfl,rfl⟩ := h.copy.sameOutput z.copy
  have eq := once (takenMono u d r) h.finish z.finish
  subst f'
  refine ⟨rfl,rfl,once (monotone u d r s).1 h.inspected z.inspected,rfl,
    once (monotone u d r s).2.2 h.waitCross z.waitCross,
    once (postedMono u d r) h.publish z.publish,?_,rfl⟩
  rcases Nat.lt_trichotomy l l' with lt|eq|gt
  · have old := (h.held l' lt (Nat.le_of_lt z.order.2.2.2.2)).1
    rw [z.receive.free] at old
    contradiction
  · exact eq
  · have old := (z.held l gt (Nat.le_of_lt h.order.2.2.2.2)).1
    rw [h.receive.free] at old
    contradiction

theorem included (lt : f < n) : j < taken u d r n :=
  Nat.lt_of_lt_of_le h.finish.2 (takenMono u d r (f+1) n lt)

theorem interval :
    taken u d r l ≤ j ∧ j < taken u d r (f+1) ∧
    taken u d r (f+1) ≤ posted u d r l ∧ posted u d r l ≤ taken u d r l + 4 := by
  have ring := N9.Batching.reachable (a.policy_valid d r) ((u.sound l).endp d r).ring
  refine ⟨Nat.le_trans (takenMono u d r l f (Nat.le_of_lt h.order.2.2.2.2)) h.finish.1,
    h.finish.2,Nat.le_trans (Nat.le_of_eq h.receive.value) (Nat.min_le_right _ _),?_⟩
  rw [posted,Run.owner,← ((u.sound l).endp d r).equal]
  exact Nat.le_trans ring.capacity (Nat.add_le_add_right ring.returned 4)
end Path

#assert_proof_axioms path
#assert_proof_axioms Path.unique
#assert_proof_axioms Path.interval
end Q1.Progress.Output
