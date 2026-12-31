import PulseData
set_option maxRecDepth 8192
namespace N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
open CommVerify.EventGraph

namespace Prune

-- u and t are successive consumer cuts. No returned head is strictly
-- between them. Empty scans are indexed by their own post ordinals.
structure Batch (s : Shape) (u t : Nat) : Prop where
  advance : u < t
  finish : s.paid t
  gap : ∀ a, s.paid a → u < a → t ≤ a

-- No Shape.Valid, synthetic timestamps or chosen tail RF. The
-- successful head read can be shared by many scans. Initial credit
-- (zero) needs no such read. slack = capacity - max send batch.
structure Control {E A : Type} (s : Shape) (p : Program E A Nat)
    (x : Execution E Nat) (slack : Nat) where
  publish : Nat → E
  observe : Nat → E
  poll : Nat → E
  refund : Nat → E
  tail : A
  head : A
  progress : ∀ k, k < s.m → s.start k ≤ s.upper k
  room : ∀ k, k < s.m → s.start k ≤ s.grant k + slack
  keep : ∀ k, k+1 < s.m → s.start (k+1) ≤ s.grant k + slack →
    s.grant (k+1) = s.grant k
  tailWriters : ∀ w, p.access w = .write → p.address w = tail →
    p.writeValue w = 0 ∨ ∃ k, k < s.m ∧ w = publish k ∧ p.writeValue w = s.upper k
  published : ∀ k, k < s.m → p.release (publish k)
  taken : ∀ t, s.paid t → p.access (observe t) = .read ∧ p.address (observe t) = tail ∧
    p.acquire (observe t) ∧ x.readValue (observe t) = t
  scope : ∀ k t, k < s.m → s.paid t → p.scopeCompatible (publish k) (observe t)
  headWriters : ∀ w, p.access w = .write → p.address w = head →
    p.writeValue w = 0 ∨ ∃ a, s.paid a ∧ w = refund a ∧ p.writeValue w = a
  sampled : ∀ k, k < s.m → 0 < s.grant k →
    p.access (poll k) = .read ∧ p.address (poll k) = head ∧
    x.readValue (poll k) = s.grant k ∧ p.programOrder (poll k) (publish k)
  afterRead : ∀ t a, s.paid t → s.paid a → t ≤ a →
    p.programOrder (observe t) (refund a)

namespace Control
variable {E A : Type} {s : Shape} {p : Program E A Nat} {x : Execution E Nat}
  {slack : Nat} (c : Control s p x slack) {u t k : Nat}
include c

theorem monotone (i j : Nat) (lt : i < j) (bound : j < s.m) :
    s.upper i ≤ s.start j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have eq : s.start (j+1) = s.upper j := by simp [Shape.start]
    rw [eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|l
    · rw [e];exact Nat.le_refl _
    · exact Nat.le_trans (ih l (by omega)) (c.progress j (by omega))

theorem source (ok : Consistent p x) (b : Batch s u t) :
    ∃ i, s.choice t i ∧ x.readsFrom (c.observe t) = c.publish i := by
  obtain ⟨read,addr,_,seen⟩ := c.taken t b.finish
  have value := (ok.valueAgreement read).symm.trans seen
  rcases c.tailWriters _ (ok.rfIsWrite read) ((ok.rfSameAddress read).trans addr) with
      zero | ⟨i,bound,rf,val⟩
  · have := b.advance
    omega
  · exact ⟨i,⟨bound,val.symm.trans value⟩,rf⟩

-- Only the tail needs release/acquire. Both endpoints of the resulting
-- order are on the same generic head cell. A relaxed head is sufficient
-- for this exclusion, which says nothing about payload retirement.
theorem priorCredit (ok : Consistent p x) (b : Batch s u t) (hk : k < s.m)
    (rf : x.readsFrom (c.observe t) = c.publish k) : s.grant k ≤ u := by
  apply Nat.le_of_not_gt
  intro later
  obtain ⟨rd,addr,sample,before⟩ := c.sampled k hk (by omega)
  have val := (ok.valueAgreement rd).symm.trans sample
  rcases c.headWriters _ (ok.rfIsWrite rd) ((ok.rfSameAddress rd).trans addr) with
      zero | ⟨a,paid,fromHead,written⟩
  · omega
  · have next := b.gap a paid (by omega)
    obtain ⟨load,_,acq,_⟩ := c.taken t b.finish
    have order := ok.handoff load rf (c.published k hk) acq (c.scope k t hk b.finish)
      before (c.afterRead t a b.finish paid next)
    exact ok.noFutureSource rd order fromHead

theorem necessary (ok : Consistent p x) (b : Batch s u t) (hk : k < s.m)
    (empty : s.start k = t) (rf : x.readsFrom (c.observe t) = c.publish k) :
    t ≤ s.grant k + slack ∧ s.grant k ≤ u :=
  ⟨empty ▸ c.room k hk,c.priorCredit ok b hk rf⟩

theorem excludeLarge (ok : Consistent p x) (b : Batch s u t) (large : u + slack < t)
    (hk : k < s.m) (empty : s.start k = t) :
    x.readsFrom (c.observe t) ≠ c.publish k := by
  intro rf
  have := c.necessary ok b hk empty rf
  omega

theorem firstWhenLarge (ok : Consistent p x) (b : Batch s u t) (large : u + slack < t) :
    ∃ i, s.choice t i ∧ s.start i < t ∧ x.readsFrom (c.observe t) = c.publish i ∧
      ∀ j, s.choice t j → i ≤ j := by
  obtain ⟨i,choice,rf⟩ := c.source ok b
  have lim := c.priorCredit ok b choice.1 rf
  have space := c.room i choice.1
  refine ⟨i,choice,by omega,rf,?_⟩
  rintro j ⟨_,endAt⟩
  apply Nat.le_of_not_gt
  intro earlier
  have := c.monotone _ _ earlier choice.1
  omega

-- If k is an empty scan then every admission up to the next hit j
-- starts at the same tail. The poll credit cannot be refreshed there.
theorem held (hk : k < s.m) {j : Nat} (le : k ≤ j) (hj : j < s.m)
    (same : s.start k = s.start j) : s.grant j = s.grant k := by
  induction j with
  | zero => rw [show k = 0 by omega]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with e|l
    · rw [e]
    have atPrev : s.start k = s.start j := by
      have eq : s.start (j+1) = s.upper j := by simp [Shape.start]
      have hi := c.progress j (by omega)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with a|a
      · rw [a]
      have low := Nat.le_trans (c.progress k hk) (c.monotone k j a (by omega))
      omega
    have prior := ih (by omega) (by omega) atPrev
    have enough := c.room k hk
    exact (c.keep j hj (by omega)).trans prior

theorem retained (ok : Consistent p x) (b : Batch s u t) (hk : k < s.m)
    (empty : s.start k = t) (rf : x.readsFrom (c.observe t) = c.publish k)
    {j : Nat} (hj : j < s.m) (same : s.start j = t) (next : t < s.upper j) :
    s.grant j ≤ u := by
  have le : k ≤ j := Nat.le_of_not_gt fun lt => by
    have := c.monotone j k lt hk
    omega
  rw [c.held hk le hj (empty.trans same.symm)]
  exact c.priorCredit ok b hk rf

theorem firstByHead (ok : Consistent p x) (b : Batch s u t)
    {j : Nat} (hj : j < s.m) (same : s.start j = t) (next : t < s.upper j)
    (late : u < s.grant j) :
    ∃ i, s.choice t i ∧ s.start i < t ∧ x.readsFrom (c.observe t) = c.publish i ∧
      ∀ r, s.choice t r → i ≤ r := by
  obtain ⟨i,choice,rf⟩ := c.source ok b
  have lt : s.start i < t := by
    have le := c.progress i choice.1
    rw [choice.2] at le
    rcases Nat.eq_or_lt_of_le le with e|l
    · exact False.elim ((Nat.not_lt_of_ge (c.retained ok b choice.1 e rf hj same next)) late)
    · exact l
  refine ⟨i,choice,lt,rf,?_⟩
  rintro r ⟨_,endAt⟩
  apply Nat.le_of_not_gt
  intro earlier
  have := c.monotone _ _ earlier choice.1
  omega

theorem firstFour (four : slack = 2) (ok : Consistent p x) (b : Batch s 0 4)
    (pulses : s.upper 0 = 2 ∧ s.upper 1 = 4 ∧ s.upper 2 = 4 ∧ 2 < s.m) :
    s.choice 4 1 ∧ s.choice 4 2 ∧ x.readsFrom (c.observe 4) = c.publish 1 ∧
      x.readsFrom (c.observe 4) ≠ c.publish 2 := by
  obtain ⟨l,m,n,bound⟩ := pulses
  have h1 : s.choice 4 1 := ⟨by omega,m⟩
  obtain ⟨i,hi,_,rf,first⟩ := c.firstWhenLarge ok b (by omega)
  have le := first 1 h1
  have a := hi.2
  have nz : i ≠ 0 := fun e => by rw [e,l] at a;contradiction
  rw [show i = 1 by omega] at rf
  exact ⟨h1,⟨bound,n⟩,rf,c.excludeLarge ok b (by omega) bound m⟩

#assert_proof_axioms source
#assert_proof_axioms necessary
#assert_proof_axioms excludeLarge
#assert_proof_axioms firstWhenLarge
#assert_proof_axioms retained
#assert_proof_axioms firstByHead
#assert_proof_axioms firstFour

end Control

namespace FourExample
-- A control-only witness. Publication 2 must observe head 4 to
-- reserve, so it cannot itself supply the acquire paying that head.
--   producer   P(2)@0  P(4)@1                        poll(4)@4  P(4)@5
--   consumer                    read(4)@2  ack(4)@3
def sample : Shape where
  dst := 0
  channel := 0
  scans := [{(default : Scan) with top := 2}, {(default : Scan) with top := 4},
    {(default : Scan) with top := 4, grant := 4}]
  hits := List.replicate 4 {(default : Hit) with seen := 4}

def access (a : Nat) : Access :=
  if a = 2 ∨ a = 4 then .read else if a ≤ 5 then .write else .other
def cell (a : Nat) : Bool := decide (a = 3 ∨ a = 4)
def val (a : Nat) := if a = 0 then 2 else 4
def P : Program Nat Bool Nat where
  access := access
  address := cell
  writeValue := val
  programOrder a b := a < b ∧ ((a = 2 ∧ b = 3) ∨
    ((a = 0 ∨ a = 1 ∨ a = 4) ∧ (b = 1 ∨ b = 4 ∨ b = 5)))
  release a := a = 0 ∨ a = 1 ∨ a = 5
  acquire a := a = 2
  scopeCompatible _ _ := True
  initializes _ := False

def X : Execution Nat Nat where
  readsFrom a := a-1
  readValue a := val (a-1)
  cause a b := a < b
  coherence a b := access a = .write ∧ access b = .write ∧ cell a = cell b ∧ a < b

theorem reads {a : Nat} (rd : P.access a = .read) : a = 2 ∨ a = 4 := by
  change access a = .read at rd
  unfold access at rd
  split at rd
  · assumption
  · split at rd <;> contradiction

theorem consistent : Consistent P X where
  rfIsWrite rd := by rcases reads rd with rfl|rfl <;> rfl
  rfSameAddress rd := by rcases reads rd with rfl|rfl <;> rfl
  valueAgreement _ := rfl
  programOrderCausal link := link.1
  directSyncCausal rd _ _ _ := by rcases reads rd with rfl|rfl <;> simp [X]
  causeTrans := Nat.lt_trans
  causeIrrefl _ := Nat.lt_irrefl _
  coherenceTyped h := ⟨h.1,h.2.1,h.2.2.1⟩
  coherenceTrans h l := ⟨h.1,l.2.1,h.2.2.1.trans l.2.2.1,Nat.lt_trans h.2.2.2 l.2.2.2⟩
  coherenceIrrefl _ h := Nat.lt_irrefl _ h.2.2.2
  coherenceTotal := by
    intro a b wa wb eq ne
    rcases Nat.lt_or_gt_of_ne ne with l|l
    · exact .inl ⟨wa,wb,eq,l⟩
    · exact .inr ⟨wb,wa,eq.symm,l⟩
  causalWritesCoherent a b eq ord := ⟨a,b,eq,ord⟩
  initializationCoherent := by intros;contradiction
  noCommunicationCycle := by
    intro a b lt com
    change a < b at lt
    cases com with
    | readsFrom rd => rcases reads rd with rfl|rfl <;> contradiction
    | fromRead _ co =>
      have edge : b-1 < a := co.2.2.2
      omega

theorem only {t} (paid : sample.paid t) : t = 4 := by
  obtain ⟨pos,bound,eq⟩ := paid
  change t ≤ 4 at bound
  rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl <;>
    first | rfl | contradiction

theorem short {k} (bound : k < sample.m) : k = 0 ∨ k = 1 ∨ k = 2 := by
  change k < 3 at bound
  omega

def graph : Control sample P X 2 where
  publish k := if k = 2 then 5 else k
  observe _ := 2
  poll _ := 4
  refund _ := 3
  tail := false
  head := true
  progress k hk := by rcases short hk with rfl|rfl|rfl <;> decide
  room k hk := by rcases short hk with rfl|rfl|rfl <;> decide
  keep := by
    intro k bound
    change k+1 < 3 at bound
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide
  tailWriters := by
    intro w wr addr
    change access w = .write at wr
    change cell w = false at addr
    simp [cell] at addr
    unfold access at wr
    split at wr
    · contradiction
    split at wr
    case isFalse => contradiction
    rcases (show w=0 ∨ w=1 ∨ w=5 by omega) with rfl|rfl|rfl
    · exact .inr ⟨0,by decide,rfl,rfl⟩
    · exact .inr ⟨1,by decide,rfl,rfl⟩
    · exact .inr ⟨2,by decide,rfl,rfl⟩
  published k hk := by rcases short hk with rfl|rfl|rfl <;> simp [P]
  taken t paid := by rw [only paid];exact ⟨rfl,rfl,rfl,rfl⟩
  scope := by intros;trivial
  headWriters := by
    intro w wr addr
    change access w = .write at wr
    change cell w = true at addr
    simp [cell] at addr
    unfold access at wr
    split at wr
    · contradiction
    split at wr
    case isFalse => contradiction
    have : w = 3 := by omega
    subst w
    exact .inr ⟨4,by decide,rfl,rfl⟩
  sampled k hk := by rcases short hk with rfl|rfl|rfl <;> simp only [P] <;> decide
  afterRead := by intros;simp [P]

theorem nonempty :
    Consistent P X ∧ ¬P.release (graph.refund 4) ∧ ¬P.acquire (graph.poll 2) ∧
    sample.choice 4 1 ∧ sample.choice 4 2 ∧
    X.readsFrom (graph.observe 4) = graph.publish 1 ∧
    X.readsFrom (graph.observe 4) ≠ graph.publish 2 := by
  have b : Batch sample 0 4 := ⟨by decide,by decide,fun _ paid _ => Nat.le_of_eq (only paid).symm⟩
  exact ⟨consistent,by simp [P,graph],by simp [P,graph],graph.firstFour rfl consistent b (by decide)⟩

#assert_proof_axioms nonempty
end FourExample

end Prune
end N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph.Nvl.Site.Active.Repeat
