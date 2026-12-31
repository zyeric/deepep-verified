import AMOpenFacts

/-! A record of even one field of a peer write exposes both the
issue identity and the deposit tick. Consequently the extension
criterion does not depend on comparing Posting objects by fiat. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue Ticket Fact ticket label fact recorded byCut
  deposit reverse)
set_option maxRecDepth 65536
set_option maxHeartbeats 13500000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat}
    {p : Posting v} {q : Posting w} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}

theorem identifyWrite {x : p.Written} {i : Event q} {f : F}
    (eq : fact u.bytes init q i = fact u.bytes cold p (deposit p x f)) :
    ∃ y : q.Written, ticket y.val = ticket x.val ∧ q.tick y.val = p.tick x.val := by
  have name := congrArg Fact.name eq
  rcases i with land | buf | (⟨y,g⟩ | used) | tile | out
  · cases name
  · cases name
  · have pair : (ticket y.val,g) = (ticket x.val,f) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj name)))
    have clock : 2*q.tick y.val = 2*p.tick x.val := congrArg (fun a : Fact => a.time.1) eq
    exact ⟨y,(Prod.mk.inj pair).1,by omega⟩
  · cases name
  · cases name
  cases name

theorem deposits (same : Viability.PairedSame v w n)
    (all : _root_.W2.Stream.recorded u.bytes cold p n = _root_.W2.Stream.recorded u.bytes init q n) : Includes same p q := by
  intro i sent lt
  let x : p.Written := ⟨i,sent⟩
  let j := i.across same (Nat.lt_of_le_of_lt (p.lower i sent) lt)
  have live := (_root_.W2.Mask.wr.mp
    ((_root_.W2.Stream.posted (n := n) u.bytes cold p x (.x 7)).mpr lt)).1
  have seen := (congrFun all (fact u.bytes cold p (deposit p x (.x 7)))).mp
    ⟨_,live,rfl⟩
  obtain ⟨_,_,sameFact⟩ := seen
  obtain ⟨y,eq,tick⟩ := identifyWrite (u := u) (x := x) (f := .x 7) sameFact
  have tag : ticket y.val = ticket j := eq
  have sameIssue : y.val = j := y.val.key j
    (congrArg (fun a : Ticket => (a.1,a.2.2.point.channel,a.2.1)) tag)
    (congrArg (fun a : Ticket => a.2.2.point.index) tag)
  change q.sent j ∧ q.tick j = p.tick i
  rw [← sameIssue]
  exact ⟨y.property,tick⟩

theorem record_iff (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (same : Viability.PairedSame v w n) :
    _root_.W2.Stream.recorded u.bytes cold p n = _root_.W2.Stream.recorded u.bytes init q n ↔ Keeps same p q :=
  ⟨fun eq => ⟨deposits (u := u) same eq,deposits (u := u) (_root_.W2.Stream.reverse same) eq.symm⟩,
    fun eq => records u cold init eq (Nat.le_refl n)⟩

/-- The target is fixed. A single q represents every earlier cut,
including all active records other than deposits. -/
theorem dueRecords_iff (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (same : Viability.PairedSame v w n)
    (done : w.Finished m) (p : Posting v) :
    Due p n ↔ ∃ q : Posting w, ∀ k, k ≤ n →
      _root_.W2.Stream.recorded u.bytes cold p k = _root_.W2.Stream.recorded u.bytes init q k := by
  rw [due_iff same init done p]
  exact exists_congr fun _ =>
    ⟨fun kept _ le => records u cold init kept le,
      fun eq => (record_iff u cold init same).mp (eq n (Nat.le_refl _))⟩

#assert_proof_axioms identifyWrite
#assert_proof_axioms deposits
#assert_proof_axioms record_iff
#assert_proof_axioms dueRecords_iff
#print axioms dueRecords_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
