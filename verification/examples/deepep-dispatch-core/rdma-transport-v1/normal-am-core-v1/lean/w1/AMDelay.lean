import AMKernel

/-! Retiming the logical peer deposit. The original Posting fixes the
sent labels and their proof-dependent event type. Its earlier tick is
not used as the new deadline. This does not retime a physical transfer
or change any receiver, publication, control or host event. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Access)
open CommVerify.DeepEP.Normal (F Use)
open EveningC.SerialCut (Schedule Time prior program execution combine)
open _root_.W2.Open (Intervals)
open _root_.W2.Stream (Posting Issue Ended Event Place Bank Owner deposit active byCut
  buffer peers tiles outputs)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

variable {B : Launch} {v : Pair.Trace B}

structure Delay (p : Posting v) (tick : Issue v → Nat) : Prop where
  lower : ∀ i, p.sent i → i.start ≤ tick i
  prior : ∀ e : Ended v, tick e.issue < e.last

theorem originalDelay (p : Posting v) : Delay p p.tick := ⟨p.lower,p.prior⟩

/-- Every set covering the completed issues can supply the carrier.
The normalization uses start only to package that set as an old Posting. -/
def normalize (sent : Issue v → Prop) (all : ∀ e : Ended v, sent e.issue) : Posting v where
  sent := sent
  tick := Issue.start
  lower _ _ := Nat.le_refl _
  mature e := ⟨all e,Nat.le_of_lt e.waiting.1⟩

theorem normalize_iff (sent : Issue v → Prop) (tick : Issue v → Nat) :
    (∃ p : Posting v, p.sent = sent ∧ Delay p tick) ↔
      (∀ i, sent i → i.start ≤ tick i) ∧ ∀ e : Ended v, sent e.issue ∧ tick e.issue < e.last := by
  constructor
  · rintro ⟨p,rfl,h⟩
    exact ⟨h.lower,fun e => ⟨(p.mature e).1,h.prior e⟩⟩
  rintro ⟨lower,all⟩
  exact ⟨normalize sent (fun e => (all e).1),rfl,lower,fun e => (all e).2⟩

/-- Credit for slot reuse already implies that the preceding issue
completed. No eventual completion of the later issue is assumed. -/
theorem Delay.ordered {p : Posting v} {tick : Issue v → Nat} (h : Delay p tick)
    (cold : v.state 0 = Pair.initial B) (x y : p.Written)
    (owner : x.val.owner = y.val.owner) (less : x.val.j < y.val.j)
    (slot : x.val.j%4 = y.val.j%4) : tick x.val < tick y.val := by
  obtain ⟨e,eq,earlier⟩ := x.val.recycle cold y.val owner less slot
  exact Nat.lt_trans (show tick x.val < e.last by rw [← eq]; exact h.prior e)
    (Nat.lt_of_lt_of_le earlier (h.lower _ y.property))

section Clocks
variable {E A U V W J : Type}

def LocalClock (s t : EveningC.SerialCut.Schedule E A) :=
  ∀ i j, s.addr i = s.addr j → (prior s i j ↔ prior t i j)

theorem LocalClock.same (s : EveningC.SerialCut.Schedule E A) : LocalClock s s := fun _ _ _ => Iff.rfl

theorem LocalClock.pair {s t : EveningC.SerialCut.Schedule E A} {u w : EveningC.SerialCut.Schedule U V}
    (a : LocalClock s t) (b : LocalClock u w) : LocalClock (combine s u) (combine t w) := by
  rintro (i|i) (j|j) eq
  · exact a i j (Sum.inl.inj eq)
  · contradiction
  · contradiction
  exact b i j (Sum.inr.inj eq)

variable (b : Bank W J A)

theorem bankWW (x y : W) (eq : b.addr x = b.addr y) :
    EveningC.SerialCut.lt (b.put x) (b.put y) ↔ b.gen x < b.gen y := by
  refine ⟨?_,b.rank x y eq⟩
  intro edge
  rcases Nat.lt_trichotomy (b.gen x) (b.gen y) with less|same|more
  · exact less
  · have sameKey := b.key x y eq same
    subst y
    exact (EveningC.SerialCut.irrefl _ edge).elim
  exact (EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans edge
    (b.rank y x eq.symm more))).elim

theorem bankWR (x : W) (r : J) (eq : b.addr x = b.addr (b.target r)) :
    EveningC.SerialCut.lt (b.put x) (b.get r) ↔ b.gen x ≤ b.gen (b.target r) := by
  constructor
  · intro edge
    exact Nat.le_of_not_lt (fun later => EveningC.SerialCut.irrefl _
      (EveningC.SerialCut.trans edge (b.reuse r x eq.symm later)))
  intro le
  rcases Nat.eq_or_lt_of_le le with same|before
  · rw [b.key x _ eq same]
    exact b.ready r
  exact EveningC.SerialCut.trans (b.rank x _ eq before) (b.ready r)

theorem bankRW (r : J) (x : W) (eq : b.addr (b.target r) = b.addr x) :
    EveningC.SerialCut.lt (b.get r) (b.put x) ↔ b.gen (b.target r) < b.gen x := by
  refine ⟨?_,b.reuse r x eq⟩
  intro edge
  exact Nat.lt_of_not_ge (fun le => EveningC.SerialCut.irrefl _
    (EveningC.SerialCut.trans edge ((bankWR b x r eq.symm).mpr le)))
end Clocks

section Stream
variable (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B)
  (p : Posting v) (tick : Issue v → Nat) (h : Delay p tick)
local notation "base" => _root_.W2.Stream.trace a cold p

def slowPeers : Bank (p.Written × F) (Ended v × Use) (Owner × Nat × F) :=
  { peers a cold p with
    put := fun x => (2*tick x.1.val,3)
    rank := by
      intro x y eq less
      obtain ⟨own,rest⟩ := Prod.mk.inj eq
      exact .inl (Nat.mul_lt_mul_of_pos_left
        (h.ordered cold x.1 y.1 own less (Prod.mk.inj rest).1) (by decide))
    ready := fun x => .inl (Nat.mul_lt_mul_of_pos_left (h.prior x.1) (by decide))
    reuse := by
      intro x y eq less
      obtain ⟨own,rest⟩ := Prod.mk.inj eq
      have first := x.1.reuse y.1.val own less (Prod.mk.inj rest).1
      exact .inl (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_of_lt_of_le first (h.lower _ y.1.property)) (by decide)) }

noncomputable def slow : EveningC.SerialCut.Schedule (Event p) Place :=
  combine (_root_.W2.Open.Joint.both v a) (combine (buffer a v).ops
    (combine (slowPeers a cold p tick h).ops (combine (tiles a v).ops (outputs a v).ops)))

local notation "later" => slow a cold p tick h

theorem slowOriginal : slow a cold p p.tick (originalDelay p) = base := rfl

theorem slowMetadata :
    (later).access = (base).access ∧ (later).addr = (base).addr ∧
    (later).value = (base).value ∧ (later).fromWrite = (base).fromWrite :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem slowProgram : program later = ordered (program base) (prior later) := rfl

theorem slowOrdered (R : Event p → Event p → Prop) :
    ordered (program later) R = ordered (program base) R := rfl

theorem slowOther {i : Event p} (no : ¬ ∃ x f, i = deposit p x f) :
    (later).time i = (base).time i := by
  rcases i with left | buf | (x|r) | rest
  · rfl
  · rfl
  · exact (no ⟨x.1,x.2,rfl⟩).elim
  · rfl
  rfl

theorem slowPosted (x : p.Written) (f : F) (k : Nat) :
    byCut later k (deposit p x f) ↔ tick x.val < k := by
  constructor
  · intro live
    have early := live.2
    change 2*tick x.val < 2*k at early
    omega
  intro before
  refine ⟨?_,?_⟩
  · change Access.write ≠ .other
    decide
  change 2*tick x.val < 2*k
  omega

theorem slowSpans : Intervals later :=
  _root_.W2.Stream.pair (_root_.W2.Open.Joint.productIntervals
    (f := fun d => _root_.W2.Open.Landing.graph v (a d))
    (fun d => (_root_.W2.Open.Landing.projects cold (a d)).limit))
    (_root_.W2.Stream.pair (buffer a v).spans (_root_.W2.Stream.pair
      (slowPeers a cold p tick h).spans
      (_root_.W2.Stream.pair (tiles a v).spans (outputs a v).spans)))

theorem slowRanked : Ranked (program later) := by
  have numerals := numbered_pair (numbered_joint a v)
    (numbered_pair (numbered_bank (buffer a v))
      (numbered_pair (numbered_bank (slowPeers a cold p tick h))
        (numbered_pair (numbered_bank (tiles a v)) (numbered_bank (outputs a v)))))
  exact numbered_ranked numerals (slowSpans a cold p tick h)

theorem slowPeerClock : LocalClock (slowPeers a cold p tick h).ops (peers a cold p).ops := by
  let x := slowPeers a cold p tick h
  let y := peers a cold p
  rintro (i|i) (j|j) eq
  · exact (bankWW x i j eq).trans (bankWW y i j eq).symm
  · exact (bankWR x i j eq).trans (bankWR y i j eq).symm
  · exact (bankRW x i j eq).trans (bankRW y i j eq).symm
  exact Iff.rfl

theorem slowClock : LocalClock later base :=
  LocalClock.pair (LocalClock.same (_root_.W2.Open.Joint.both v a))
    (LocalClock.pair (LocalClock.same (buffer a v).ops)
      (LocalClock.pair (slowPeerClock a cold p tick h)
        (LocalClock.same (combine (tiles a v).ops (outputs a v).ops))))

theorem slowLocal : localOrder (program later) = localOrder (program base) := by
  funext i j
  apply propext
  constructor
  · exact fun c => ⟨(slowClock a cold p tick h i j c.2.1).mp c.1,c.2⟩
  exact fun c => ⟨(slowClock a cold p tick h i j c.2.1).mpr c.1,c.2⟩

theorem slowBasis : basis (program later) = basis (program base) := by
  funext i j
  unfold basis
  rw [slowLocal]

theorem slowCoherence : (execution later).coherence = (execution base).coherence := by
  funext i j
  apply propext
  constructor
  · exact fun c => ⟨c.1,c.2.1,c.2.2.1,(slowClock a cold p tick h i j c.2.2.1).mp c.2.2.2⟩
  exact fun c => ⟨c.1,c.2.1,c.2.2.1,(slowClock a cold p tick h i j c.2.2.1).mpr c.2.2.2⟩

theorem slowLeast (R : Event p → Event p → Prop) : least later R = least base R :=
  congrArg (fun co => Execution.mk (execution base).readsFrom (execution base).readValue co
    (Chain R)) (slowCoherence a cold p tick h)

theorem slowDepends {i j : Event p} (d : Depends p i j) : (program later).programOrder i j := by
  cases d with
  | input => exact .inr ⟨rfl,Nat.lt_succ_self 0⟩
  | post x f =>
    have le := h.lower x.val x.property
    change EveningC.SerialCut.lt (2*x.val.start,2) (2*tick x.val,3)
    unfold EveningC.SerialCut.lt
    omega
  | save => exact .inr ⟨rfl,Nat.succ_pos _⟩
  | arg => exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  | operand => exact .inr ⟨rfl,Nat.succ_pos _⟩

theorem slowInside (k : Nat) {i j : Event p} (d : Depends p i j) (on : byCut later k j) :
    byCut later k i := by
  have edge := slowDepends a cold p tick h d
  have rd : (later).access i = .read := by
    cases d with
    | input x f => exact _root_.W2.Stream.loadActive a cold p x f
    | _ => rfl
  have left : active later i := by
    unfold active
    rw [rd]
    decide
  exact (_root_.W2.Stream.family (slowSpans a cold p tick h)).past k i j
    ⟨left,on.1,edge⟩ on
end Stream

#assert_proof_axioms originalDelay
#assert_proof_axioms normalize_iff
#assert_proof_axioms Delay.ordered
#assert_proof_axioms LocalClock.same
#assert_proof_axioms LocalClock.pair
#assert_proof_axioms bankWW
#assert_proof_axioms bankWR
#assert_proof_axioms bankRW
#assert_proof_axioms slowOriginal
#assert_proof_axioms slowMetadata
#assert_proof_axioms slowProgram
#assert_proof_axioms slowOrdered
#assert_proof_axioms slowOther
#assert_proof_axioms slowPosted
#assert_proof_axioms slowSpans
#assert_proof_axioms slowRanked
#assert_proof_axioms slowPeerClock
#assert_proof_axioms slowClock
#assert_proof_axioms slowLocal
#assert_proof_axioms slowBasis
#assert_proof_axioms slowCoherence
#assert_proof_axioms slowLeast
#assert_proof_axioms slowDepends
#assert_proof_axioms slowInside
#print axioms slowLocal
#print axioms slowLeast
end Q1.Progress.Output.Dispatch.Late.Night.AM
