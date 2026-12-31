import AMGateRange
import W2Local

/-! Clocks representable by the original W2.Stream.Posting record.
The upper bound is the actual fullWait of each ended issue. A mere
Delay or ByRead witness is insufficient to construct such a record. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open _root_.W2.Stream (Issue Posting Ended clockAtWait)
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {t : Issue v → Nat}

def PostingClocks (v : Pair.Trace B) (t : Issue v → Nat) :=
  ∃ q : Posting v, q.tick = t

theorem waitTick (e : Ended v) : (Posting.atWait v).tick e.issue = e.time.wait :=
  (clockAtWait e.issue ((Posting.atWait v).mature e).1).2.unique e.waiting.2

theorem Visit.waitTick (a : Visit v d n) :
    (Posting.atWait v).tick a.issue = a.clock.wait := Channel.waitTick a.endAt

/-- With a prescribed carrier, the lower bounds apply to exactly
its sent issues. The same sent predicate is used in the construction. -/
theorem postingCarrier_iff (p : Posting v) (s : Issue v → Nat) :
    (∃ q : Posting v, q.sent = p.sent ∧ q.tick = s) ↔
      (∀ i, p.sent i → i.start ≤ s i) ∧ (∀ e : Ended v, s e.issue ≤ e.time.wait) := by
  constructor
  · rintro ⟨q,same,rfl⟩
    exact ⟨fun i sent => q.lower i (by rw [same]; exact sent),fun e => (q.mature e).2⟩
  rintro ⟨lo,hi⟩
  exact ⟨⟨p.sent,s,lo,fun e => ⟨(p.mature e).1,hi e⟩⟩,rfl,rfl⟩

/-- On an unfinished trace we may elect to send precisely the
ended issues. This theorem imposes no condition on unsent ticks. -/
theorem postingClocks_iff (s : Issue v → Nat) :
    PostingClocks v s ↔
      ∀ e : Ended v, e.issue.start ≤ s e.issue ∧ s e.issue ≤ e.time.wait := by
  constructor
  · rintro ⟨q,rfl⟩ e
    exact ⟨q.lower _ (q.mature e).1,(q.mature e).2⟩
  intro range
  refine ⟨⟨fun i => ∃ e : Ended v, e.issue = i,s,?_,?_⟩,rfl⟩
  · rintro i ⟨e,rfl⟩
    exact (range e).1
  intro e
  exact ⟨⟨e,rfl⟩,(range e).2⟩

theorem PostingClocks.delay (real : PostingClocks v t) (p : Posting v)
    (included : ∀ i, p.sent i → i.start ≤ t i) : Delay p t := by
  obtain ⟨q,rfl⟩ := real
  exact ⟨included,q.prior⟩

variable (cold : v.state 0 = Pair.initial B) (done : v.Finished n)

include cold done in
theorem everySent (p : Posting v) (i : Issue v) : p.sent i := by
  obtain ⟨a,eq⟩ := visit cold done i
  rw [← eq]
  exact (p.mature a.endAt).1

include cold done in
theorem sameSent (p q : Posting v) : p.sent = q.sent := by
  funext i
  exact propext ⟨fun _ => everySent cold done q i,fun _ => everySent cold done p i⟩

include cold done in
theorem postingIdentity (p q : Posting v) : p = q ↔ p.tick = q.tick := by
  refine ⟨fun eq => congrArg Posting.tick eq,?_⟩
  have same := sameSent cold done p q
  cases p
  cases q
  intro eq
  dsimp only at same eq
  cases same
  cases eq
  rfl

include cold done in
theorem postingBox_iff (s : Issue v → Nat) :
    PostingClocks v s ↔ ∀ i, i.start ≤ s i ∧ s i ≤ (Posting.atWait v).tick i := by
  rw [postingClocks_iff]
  constructor
  · intro range i
    obtain ⟨a,eq⟩ := visit cold done i
    rw [← eq,a.waitTick]
    exact range a.endAt
  intro range e
  have pair := range e.issue
  rw [waitTick e] at pair
  exact pair

include cold done in
theorem postingFixed_iff (p : Posting v) (s : Issue v → Nat) :
    PostingClocks v s ↔ ∃ q : Posting v, q.sent = p.sent ∧ q.tick = s :=
  ⟨fun ⟨q,h⟩ => ⟨q,sameSent cold done q p,h⟩,fun ⟨q,_,h⟩ => ⟨q,h⟩⟩

include cold done in
theorem postingDelay (p : Posting v) (real : PostingClocks v t) : Delay p t :=
  real.delay p (fun i _ => ((postingBox_iff cold done t).mp real i).1)

include cold done in
theorem postingRange (i : Issue v) (r : Nat) :
    (∃ p : Posting v, p.tick i = r) ↔ i.start ≤ r ∧ r ≤ (Posting.atWait v).tick i := by
  constructor
  · rintro ⟨p,rfl⟩
    exact (postingBox_iff cold done p.tick).mp ⟨p,rfl⟩ i
  intro range
  have real : PostingClocks v (singleTick i r) := by
    apply (postingBox_iff cold done _).mpr
    intro j
    by_cases eq : j = i
    · subst j
      rw [singleHere]
      exact range
    rw [singleAway _ _ _ eq]
    exact ⟨Nat.le_refl _,(Posting.atWait v).lower j (everySent cold done _ j)⟩
  obtain ⟨p,eq⟩ := real
  exact ⟨p,(congrFun eq i).trans (singleHere i r)⟩

#assert_proof_axioms waitTick
#assert_proof_axioms Visit.waitTick
#assert_proof_axioms postingCarrier_iff
#assert_proof_axioms postingClocks_iff
#assert_proof_axioms PostingClocks.delay
#assert_proof_axioms everySent
#assert_proof_axioms sameSent
#assert_proof_axioms postingIdentity
#assert_proof_axioms postingBox_iff
#assert_proof_axioms postingFixed_iff
#assert_proof_axioms postingDelay
#assert_proof_axioms postingRange
#print axioms postingClocks_iff
#print axioms postingBox_iff
#print axioms postingRange
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
