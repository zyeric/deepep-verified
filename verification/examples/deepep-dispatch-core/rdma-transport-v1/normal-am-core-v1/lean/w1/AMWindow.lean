import AMDeadline

/-! Keep the original local program, actual execution and source choices
fixed and vary only the whole-tick observations of the peer deposits.
In this question a deposit may tie its take. No serial interval is
asserted for the retimed microsteps at a tie. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Execution Access Consistent)
open CommVerify.DeepEP.Normal (F Use)
open EveningC.SerialCut (prior program combine)
open _root_.W2.Stream (Posting Issue Ended Event deposit pull take
  active date byCut buffer peers tiles outputs)
open _root_.W2.Mask (Family)
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

variable {B : Launch} {v : Pair.Trace B}

structure ByRead (p : Posting v) (tick : Issue v → Nat) : Prop where
  lower : ∀ i, p.sent i → i.start ≤ tick i
  upper : ∀ e : Ended v, tick e.issue ≤ e.last

theorem Delay.byRead {p : Posting v} {tick : Issue v → Nat} (h : Delay p tick) :
    ByRead p tick := ⟨h.lower,fun e => Nat.le_of_lt (h.prior e)⟩

theorem ByRead.ordered {p : Posting v} {tick : Issue v → Nat} (h : ByRead p tick)
    (cold : v.state 0 = Pair.initial B) (x y : p.Written)
    (owner : x.val.owner = y.val.owner) (less : x.val.j < y.val.j)
    (slot : x.val.j%4 = y.val.j%4) : tick x.val < tick y.val := by
  obtain ⟨e,eq,earlier⟩ := x.val.recycle cold y.val owner less slot
  exact Nat.lt_of_le_of_lt (show tick x.val ≤ e.last by rw [← eq]; exact h.upper e)
    (Nat.lt_of_lt_of_le earlier (h.lower _ y.property))

section Times
variable {E A U V : Type}

theorem primary_le {i j : EveningC.SerialCut.Time} (order : EveningC.SerialCut.lt i j) : i.1 ≤ j.1 := by
  rcases order with early | ⟨same,_⟩
  · exact Nat.le_of_lt early
  exact Nat.le_of_eq same

def Coarse (s t : EveningC.SerialCut.Schedule E A) :=
  ∀ i j, s.addr i = s.addr j → prior s i j → (t.time i).1 ≤ (t.time j).1

theorem Coarse.same (s : EveningC.SerialCut.Schedule E A) : Coarse s s := fun _ _ _ ordered => primary_le ordered

theorem Coarse.pair {s t : EveningC.SerialCut.Schedule E A} {u w : EveningC.SerialCut.Schedule U V}
    (a : Coarse s t) (b : Coarse u w) : Coarse (combine s u) (combine t w) := by
  rintro (i|i) (j|j) eq
  · exact a i j (Sum.inl.inj eq)
  · contradiction
  · contradiction
  exact b i j (Sum.inr.inj eq)

theorem Chain.coarse {s : EveningC.SerialCut.Schedule E A} {R : E → E → Prop} {i j : E}
    (path : Chain R i j) (time : ∀ x y, R x y → stamp s x ≤ stamp s y) :
    stamp s i ≤ stamp s j := by
  induction path with
  | edge e => exact time _ _ e
  | join _ _ a b => exact Nat.le_trans a b
end Times

section Banks
variable (a : ∀ d, Direct.Bytes B d) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (tick : Issue v → Nat)
local notation "base" => _root_.W2.Stream.trace a cold p
local notation "retimed" => raw a cold p tick

theorem peerCoarse (h : ByRead p tick) :
    Coarse (peers a cold p).ops (rawPeers a cold p tick) := by
  let b := peers a cold p
  rintro (x|r) (y|q) eq edge
  · have less := (bankWW b x y eq).mp edge
    change (x.1.val.owner,x.1.val.j%4,x.2) = (y.1.val.owner,y.1.val.j%4,y.2) at eq
    obtain ⟨own,rest⟩ := Prod.mk.inj eq
    exact Nat.mul_le_mul_left 2 (Nat.le_of_lt
      (h.ordered cold x.1 y.1 own less (Prod.mk.inj rest).1))
  · have le := (bankWR b x q eq).mp edge
    change (x.1.val.owner,x.1.val.j%4,x.2) =
      (q.1.issue.owner,q.1.issue.j%4,q.2.field) at eq
    obtain ⟨own,rest⟩ := Prod.mk.inj eq
    have before : tick x.1.val ≤ tick q.1.issue := by
      rcases Nat.eq_or_lt_of_le le with same | less
      · exact Nat.le_of_eq (congrArg tick (x.1.val.key q.1.issue own same))
      exact Nat.le_of_lt (h.ordered cold x.1 (p.done q.1) own less (Prod.mk.inj rest).1)
    exact Nat.mul_le_mul_left 2 (Nat.le_trans before (h.upper q.1))
  · have less := (bankRW b r y eq).mp edge
    change (r.1.issue.owner,r.1.issue.j%4,r.2.field) =
      (y.1.val.owner,y.1.val.j%4,y.2) at eq
    obtain ⟨own,rest⟩ := Prod.mk.inj eq
    have before := r.1.reuse y.1.val own less (Prod.mk.inj rest).1
    exact Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt before) (h.lower _ y.1.property))
  exact primary_le edge

theorem rawCoarse (h : ByRead p tick) : Coarse base retimed :=
  Coarse.pair (Coarse.same (_root_.W2.Open.Joint.both v a))
    (Coarse.pair (Coarse.same (buffer a v).ops)
      (Coarse.pair (peerCoarse a cold p tick h)
        (Coarse.same (combine (tiles a v).ops (outputs a v).ops))))

theorem coarseLinks (h : ByRead p tick) :
    ∀ i j, basis (program base) i j ∨ Depends p i j → stamp retimed i ≤ stamp retimed j := by
  intro i j step
  have bound : ((retimed).time i).1 ≤ ((retimed).time j).1 := by
    rcases step with e|d
    · exact rawCoarse a cold p tick h i j e.1.2.1 e.1.1
    exact primary_le ((rawDepends_iff a cold p tick).mpr h.lower i j d)
  unfold stamp
  omega
end Banks

section Windows
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (tick : Issue v → Nat) {R : Event p → Event p → Prop}
    {X : Execution (Event p) Nat}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "retimed" => raw u.bytes cold p tick
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution
local notation "minimal" => least base (links u cold p)

/-- For arbitrary consistent X with the required paths, RF alone tests
the upper inclusive bound. No lower-time premise enters this result. -/
theorem window_cuts_iff (g : Generates u cold p R) (ok : Consistent (ordered (program base) R) X) :
    (∀ k, Consistent (maskP (ordered (program base) R) (byCut retimed k))
      (maskX X (byCut retimed k))) ↔ ∀ e : Ended v, tick e.issue ≤ e.last := by
  have reads := (paths u cold g ok).1.reads
  have src (r) (rd : (base).access r = .read) : X.readsFrom r = (base).fromWrite r :=
    (reads r rd).source
  constructor
  · intro all e
    have seen := (_root_.W2.Mask.exactRestriction ok).mp (all (e.last+1))
    exact Nat.le_of_lt_succ ((rawBacked u.bytes cold p tick (e.last+1) src).mp seen e
      (Nat.lt_succ_self _))
  intro upper k
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  exact (rawBacked u.bytes cold p tick k src).mpr
    (fun e early => Nat.lt_of_le_of_lt (upper e) early)

/-- Necessity holds even when X has extra causes. -/
theorem window_needs (g : Generates u cold p R) (ok : Consistent (ordered (program base) R) X)
    (safe : NoBack retimed X) : ByRead p tick := by
  constructor
  · intro i sent
    let x : p.Written := ⟨i,sent⟩
    have d : Depends p (pull p i .domain) (deposit p x .domain) := .post x .domain
    obtain ⟨left,right,_⟩ := depActive u cold p d
    have early := safe (pull p i .domain) (deposit p x .domain) left right
      ((g _ _ (.inr d)).causal ok)
    change 2*i.start / 2 ≤ 2*tick i / 2 at early
    omega
  intro e
  let t : Use := .x 0
  let i := deposit p (p.done e) t.field
  let j := take p e t
  have edge : basis (program base) i j := (basis_source (i := i) (j := j)
    (_root_.W2.Stream.spans u.bytes cold p) rfl).mpr rfl
  have left : active retimed i := by change Access.write ≠ .other; decide
  have right : active retimed j := by change Access.read ≠ .other; decide
  have early := safe i j left right ((g i j (.inl edge)).causal ok)
  change 2*tick e.issue / 2 ≤ 2*e.last / 2 at early
  omega

theorem window_given (g : Generates u cold p R) (ok : Consistent (ordered (program base) R) X) :
    Family (maskP (ordered (program base) R) (active retimed)) (maskX X (active retimed))
      (date retimed) (byCut retimed) ↔ NoBack retimed X := by
  rw [calendar ok (s := retimed) rfl]
  refine ⟨And.right,fun safe => ⟨?_,safe⟩⟩
  have h := window_needs u cold p tick g ok safe
  exact (valid_iff ok (s := retimed) rfl).mp ((window_cuts_iff u cold p tick g ok).mpr h.upper)

/-- The minimal execution in this statement is computed before the
candidate retiming. The equivalence uses that same X on every cut. -/
theorem window_iff :
    Family (maskP (ordered (program base) (links u cold p)) (active retimed))
      (maskX minimal (active retimed)) (date retimed) (byCut retimed) ↔ ByRead p tick := by
  have g := linksGenerate u cold p
  have ok := least_ok (_root_.W2.Stream.spans u.bytes cold p) (linksSub u cold p)
    (generated u cold g)
  rw [window_given u cold p tick g ok]
  refine ⟨window_needs u cold p tick g ok,?_⟩
  intro h i j _ _ path
  change Chain (links u cold p) i j at path
  exact path.coarse (s := retimed) (coarseLinks u.bytes cold p tick h)

theorem window_any_iff :
    (∃ seen, Family (maskP (ordered (program base) (links u cold p)) (active retimed))
      (maskX minimal (active retimed)) (date retimed) seen) ↔ ByRead p tick := by
  have ok := least_ok (_root_.W2.Stream.spans u.bytes cold p) (linksSub u cold p)
    (generated u cold (linksGenerate u cold p))
  exact (anyCalendar ok (s := retimed) rfl).trans
    ((calendar ok (s := retimed) rfl).symm.trans (window_iff u cold p tick))
end Windows

#assert_proof_axioms Delay.byRead
#assert_proof_axioms ByRead.ordered
#assert_proof_axioms primary_le
#assert_proof_axioms Coarse.same
#assert_proof_axioms Coarse.pair
#assert_proof_axioms Chain.coarse
#assert_proof_axioms peerCoarse
#assert_proof_axioms rawCoarse
#assert_proof_axioms coarseLinks
#assert_proof_axioms window_cuts_iff
#assert_proof_axioms window_needs
#assert_proof_axioms window_given
#assert_proof_axioms window_iff
#assert_proof_axioms window_any_iff
#print axioms window_iff
#print axioms window_any_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM
