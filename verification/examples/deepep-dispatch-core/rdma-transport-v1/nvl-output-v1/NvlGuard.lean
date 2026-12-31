import NvlCredit

namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
open CommVerify.EventGraph CommVerify.ProxySnapshot

variable {E A : Type} {p : Program E A Nat} {e : Execution E Nat} {n : Nat}

-- Why receiver "head != sampled_tail" is sufficient. Same lane, one
-- epoch, no counter wrap. Empty forwarder batches may store zero or
-- repeat any positive prefix. The initial memory may also hold zero.
structure Publications (p : Program E A Nat) (addr : A) where
  post : Nat → E
  upto : Nat → Nat
  mono : ∀ i j, i ≤ j → upto i ≤ upto j
  ordered : ∀ i j, i < j → p.access (post j) = .write → p.programOrder (post i) (post j)
  all : ∀ w, p.access w = .write → p.address w = addr →
    (p.initializes w ∧ p.writeValue w = 0) ∨
    ∃ i, w = post i ∧ p.writeValue w = upto i ∧ ¬p.initializes w ∧ p.release w

structure Sample (p : Program E A Nat) (addr : A) (u : E) : Prop where
  read : p.access u = .read
  target : p.address u = addr
  acq : p.acquire u
  compatible : ∀ w, p.access w = .write → p.address w = addr → p.scopeCompatible w u

namespace Publications
variable {addr : A} (w : Publications p addr) (ok : Consistent p e)
include w ok

theorem nondecreasing {a b : E} (pre : Sample p addr a) (now : Sample p addr b)
    (seq : p.programOrder a b) : e.readValue a ≤ e.readValue b := by
  have wa := ok.rfIsWrite pre.read
  have wb := ok.rfIsWrite now.read
  have aa := (ok.rfSameAddress pre.read).trans pre.target
  have ab := (ok.rfSameAddress now.read).trans now.target
  rw [ok.valueAgreement pre.read,ok.valueAgreement now.read]
  rcases w.all _ wa aa with init | ⟨i,old,vi,fresh,rel⟩
  · rw [init.2]; exact Nat.zero_le _
  have sync := ok.directSyncCausal pre.read rel pre.acq (pre.compatible _ wa aa)
  have excludes := ok.noOlderSource now.read (ok.causeTrans sync (ok.programOrderCausal seq))
  rcases w.all _ wb ab with init | ⟨j,new,vj,_,_⟩
  · exact (excludes (ok.initializationCoherent wb wa (ab.trans aa.symm) init.1 fresh)).elim
  rcases Nat.lt_or_ge j i with lt|le
  · have before := w.ordered j i lt (old ▸ wa)
    rw [← new,← old] at before
    exact (excludes (ok.causalWritesCoherent wb wa (ab.trans aa.symm)
      (ok.programOrderCausal before))).elim
  · rw [vi,vj]; exact w.mono _ _ le

-- Producer of the strict inequality consumed by Queue.acquire.
-- q is inside the loop bounded by the signed chunk length. All
-- counters represent nonnegative, non-overflowing machine integers.
theorem chunk {b : E} (now : Sample p addr b) (head i : Nat)
    (last : head = 0 ∨ ∃ a, Sample p addr a ∧ head = e.readValue a ∧ p.programOrder a b)
    (exit : head ≠ e.readValue b) :
    head < e.readValue b ∧ (i < e.readValue b - head → head + i < e.readValue b) := by
  have le : head ≤ e.readValue b := by
    rcases last with rfl | ⟨a,pre,rfl,seq⟩
    · exact Nat.zero_le _
    · exact w.nondecreasing ok pre now seq
  omega

#assert_proof_axioms nondecreasing
#assert_proof_axioms chunk
end Publications
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl
