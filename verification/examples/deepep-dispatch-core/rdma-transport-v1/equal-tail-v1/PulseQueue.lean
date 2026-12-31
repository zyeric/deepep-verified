import PulseWitness
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph CommVerify.ProxySnapshot Prehead Device Trace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.Sampled

namespace Shape

def versions (s : Shape) (x old : Body) (c : Col) : Versions s.n 4 (s.program x old) where
  put j := .put j c
  typed j hj := ⟨by simp [program,access,hj],by intro bad;contradiction⟩
  cover := by
    intro j _ w wr addr
    rcases s.writes wr with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨i,b,rfl,hi⟩
    · cases addr
    · cases addr
    · exact .inl trivial
    · obtain ⟨eq,rfl⟩ := Cell.slot.inj addr
      exact .inr ⟨i,hi,eq,rfl⟩

-- Successful head values are recorded on hits. No assignment to
-- the RF field of any event is required.
def Reports (s : Shape) (X : Execution Op Nat) :=
  (∀ a, s.paid a → X.readValue (.see a) = a) ∧
  (∀ j, j < s.n → 0 < (s.row j).head →
    X.readValue (.poll (s.origin (s.own j))) = (s.row j).head)

end Shape
namespace Shape.Valid
variable {s : Shape} (h : s.Valid)
include h

theorem reports {X} (r : s.Records X) : s.Reports X := by
  refine ⟨r.observed,?_⟩
  intro j hj pos
  obtain ⟨b,_,_,_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := h.hit j hj
  obtain ⟨le,need,eq⟩ := (h.batch _ b).2.2.2.2.2.2.2.2.2.2.1 (by omega)
  rw [r.retained _ (by omega) need,eq,head]

-- A refresh in a miss is observable through the first following
-- hit. No claim for an unobserved terminal refresh.
theorem retained {X} (obs : s.Reports X) : s.Records X := by
  refine ⟨obs.1,?_⟩
  intro k hk need
  obtain ⟨valid,atK,head⟩ := (h.batch _ hk).2.2.2.2.2.2.2.2.2.2.2.1 need
  have pos := (h.fresh hk need).2.1.1
  have seen := obs.2 _ valid (by omega)
  rwa [atK,head] at seen

def queue (x old : Body) {X : Execution Op Nat} (obs : s.Reports X) :
    Queue s.n (s.program x old) X where
  tail := .tail
  signal := Op.post
  upto k := if k < s.m then s.upper k else 0
  batch := s.own
  locate := by
    intro j hj k gt
    split at gt
    · exact h.locate hj (by assumption) gt
    · omega
  published := by
    intro w wr addr
    rcases s.writes wr with ⟨k,rfl,hk⟩|⟨_,rfl,_⟩|⟨_,_,rfl⟩|⟨_,_,rfl,_⟩
    · exact .inr ⟨k,rfl,by rw [ite_eq_left hk];rfl,trivial⟩
    all_goals cases addr
  ordered i k lt wr := by
    have bound : k < s.m := by
      by_cases b : k < s.m
      · exact b
      simp [program,access,b] at wr
    exact .send i k lt bound
  observe j := .see (s.seen j)
  acquire j hj := by
    obtain ⟨_,_,_,gt,_,paid,_⟩ := h.place j hj
    exact ⟨by simp [program,access,paid],rfl,trivial,by rw [obs.1 _ paid];exact gt⟩
  compatible := by intros;trivial
  head := .head
  ack := Op.pay
  paid := s.paid
  refunds := by
    intro w wr addr
    rcases s.writes wr with ⟨_,rfl,_⟩|⟨a,rfl,pa⟩|⟨_,_,rfl⟩|⟨_,_,rfl,_⟩
    · cases addr
    · exact .inr ⟨a,rfl,rfl,pa,pa.2.1⟩
    all_goals cases addr
  mid _ _ lt := lt
  submit j a lt paid bound :=
    .submit _ _ (h.place j (by omega)).2.2.2.2.2.1 paid (h.preceding lt paid).1
  poll j := .poll (s.origin (s.own j))
  initial j := s.start (s.own j)
  admit j lo hj := by
    obtain ⟨hk,low,high,_⟩ := h.place j hj
    obtain ⟨le,req,_,_⟩ := h.credit j lo hj
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := h.hit j hj
    have := h.bounds _ hk
    have valid := Nat.lt_of_le_of_lt le hk
    refine ⟨by simp [program,access,valid,req],rfl,trivial,low,by omega,?_,.fund _ _ le hk req⟩
    rw [obs.2 j hj (by omega),head];omega
  scopes := by intros;trivial

theorem sourceOf {x old : Body} {X : Execution Op Nat}
    (ok : Consistent (s.program x old) X) (obs : s.Reports X) {a} (pa : s.paid a) :
    ∃ k, s.choice a k ∧ X.readsFrom (.see a) = .post k ∧
      X.cause (.post k) (.see a) ∧ ∀ j, j < a → s.own j ≤ k := by
  have rd : (s.program x old).access (.see a) = .read := by simp [program,access,pa]
  have wr := ok.rfIsWrite rd
  have eq := ok.rfSameAddress rd
  have val := (ok.valueAgreement rd).symm.trans (obs.1 a pa)
  rcases s.writes wr with ⟨k,rf,hk⟩|⟨_,rf,_⟩|⟨_,_,rf⟩|⟨_,_,rf,_⟩
  · rw [rf] at val
    have co := ok.directSyncCausal rd (by rw [rf];trivial) (by trivial) (by trivial)
    rw [rf] at co
    have bound := pa.2.1
    have same : s.upper k = a := val
    exact ⟨k,⟨hk,same⟩,rf,co,fun j lt => h.locate (by omega) hk (by omega)⟩
  all_goals rw [rf] at eq;cases eq

#assert_proof_axioms sourceOf
end Shape.Valid
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
