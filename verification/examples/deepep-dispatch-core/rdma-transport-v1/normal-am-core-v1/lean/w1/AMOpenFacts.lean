import AMOpenPost
import W2Congruence

/-! Transport all active records, including landing operations that
cannot be recovered from a completed output row. The two posting rules
can differ, and can depend on the future. Equality of their recorded
prefixes is exactly equality of their deposit decisions at that cut. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue Ticket Fact ticket label fact recorded byCut
  fill pull deposit take store stage emit fetch reverse sameLanding uniqueLabel)
open EveningC.SerialCut (double)
set_option maxRecDepth 65536
set_option maxHeartbeats 13500000

variable {B : Launch} {v w : Pair.Trace B} {n k m : Nat}
    {p : Posting v} {q : Posting w} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "alt" => _root_.W2.Stream.trace u.bytes init q

structure Match (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (i : Event p) (j : Event q) : Prop where
  left : byCut (_root_.W2.Stream.trace u.bytes cold p) n i
  right : byCut (_root_.W2.Stream.trace u.bytes init q) n j
  data : fact u.bytes cold p i = fact u.bytes init q j

variable {i i' : Event p} {j j' : Event q}

theorem Match.swap (a : Match u cold init n i j) : Match u init cold n j i :=
  ⟨a.right,a.left,a.data.symm⟩

theorem Match.only (a : Match u cold init n i j) (b : Match u cold init n i j') : j = j' :=
  uniqueLabel q _ _ (congrArg Fact.name (a.data.symm.trans b.data))

theorem Match.stamp (a : Match u cold init n i j) (k : Nat) :
    byCut sch k i ↔ byCut alt k j := by
  have time : (sch).time i = (alt).time j := congrArg Fact.time a.data
  constructor
  · intro live
    exact ⟨a.right.1,by rw [← time]; exact live.2⟩
  intro live
  exact ⟨a.left.1,by rw [time]; exact live.2⟩

theorem Match.fromLeft (atI : byCut sch n i)
    (e : fact u.bytes init q j = fact u.bytes cold p i) : Match u cold init n i j := by
  refine ⟨atI,⟨?_,?_⟩,e.symm⟩
  · change (fact u.bytes init q j).access ≠ .other
    rw [e]
    exact atI.1
  change (fact u.bytes init q j).time.1 < 2*n
  rw [e]
  exact atI.2

private noncomputable def inRecord (u : DLayout.SharedInput B) (v : Pair.Trace B)
    (d : D) (op : EveningC.Reuse.Projection.Op) :=
  Fact.mk (.inl (d,op)) (_root_.W2.Open.Landing.access v d op)
    (.inl (d,EveningC.Reuse.Projection.address op))
    (_root_.W2.Open.Landing.word v (u.bytes d) op)
    (double (_root_.W2.Open.Landing.mark v d op)) (.inl (d,EveningC.Reuse.Projection.source op))

private def outRecord (u : DLayout.SharedInput B) (p : Posting v)
    (x : p.Written) (f : F) (k : Nat) :=
  Fact.mk (label p (deposit p x f)) .write
    (.inr (.inr (.inl (x.val.owner,x.val.j%4,f)))) (x.val.word u.bytes f)
    (2*k,3) (label p (deposit p x f))

/-- The only branch requiring an extra hypothesis is deposit.
The same raw controls already suffice for every other event kind. -/
theorem matchForward {same : Viability.PairedSame v w n} (inc : Includes same p q)
    (init : w.state 0 = Pair.initial B) (live : byCut sch n i) :
    ∃ j : Event q, Match u cold init n i j := by
  have time := live.2
  rcases i with ⟨d,op⟩|buf|rest
  · change 2*(_root_.W2.Open.Landing.mark v d op).1 < 2*n at time
    obtain ⟨act,data,clock⟩ := sameLanding same (u.bytes d) op live.1 (by omega)
    refine ⟨.inl (d,op),Match.fromLeft live ?_⟩
    change inRecord u w d op = inRecord u v d op
    unfold inRecord
    rw [act,data,clock]
  · rcases buf with ⟨x,f⟩|⟨x,f⟩
    · change 2*x.start < 2*n at time
      exact ⟨fill q (x.across same (by omega)) f,Match.fromLeft live rfl⟩
    change 2*x.start < 2*n at time
    exact ⟨pull q (x.across same (by omega)) f,Match.fromLeft live rfl⟩
  rcases rest with peers|other
  · rcases peers with ⟨x,f⟩|⟨e,a⟩
    · change 2*p.tick x.val < 2*n at time
      have early : p.tick x.val < n := by omega
      have got := inc x.val x.property early
      let y : q.Written := ⟨x.val.across same
        (Nat.lt_of_le_of_lt (p.lower x.val x.property) early),got.1⟩
      refine ⟨deposit q y f,Match.fromLeft live ?_⟩
      change outRecord u q y f (q.tick y.val) = outRecord u p x f (p.tick x.val)
      exact congrArg (outRecord u p x f) got.2
    change 2*e.last < 2*n at time
    exact ⟨take q (e.across same cold (by omega)) a,Match.fromLeft live rfl⟩
  rcases other with tile|out
  · rcases tile with ⟨e,b⟩|⟨e,b⟩
    · change 2*e.last < 2*n at time
      exact ⟨store q (e.across same cold (by omega)) b,Match.fromLeft live rfl⟩
    change 2*e.last < 2*n at time
    exact ⟨stage q (e.across same cold (by omega)) b,Match.fromLeft live rfl⟩
  rcases out with ⟨e,f⟩|⟨e,f⟩
  · change 2*e.last < 2*n at time
    exact ⟨emit q (e.across same cold (by omega)) f,Match.fromLeft live rfl⟩
  change 2*e.last < 2*n at time
  exact ⟨fetch q (e.across same cold (by omega)) f,Match.fromLeft live rfl⟩

theorem recordsForward {same : Viability.PairedSame v w n}
    (inc : Includes same p q) (init : w.state 0 = Pair.initial B)
    (le : k ≤ n) {f : Fact} (seen : _root_.W2.Stream.recorded u.bytes cold p k f) :
    _root_.W2.Stream.recorded u.bytes init q k f := by
  obtain ⟨x,atX,rfl⟩ := seen
  have atN : byCut sch n x := ⟨atX.1,Nat.lt_of_lt_of_le atX.2 (Nat.mul_le_mul_left 2 le)⟩
  obtain ⟨y,hit⟩ := matchForward (u := u) inc init atN
  exact ⟨y,(hit.stamp k).mp atX,hit.data.symm⟩

theorem records (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) {same : Viability.PairedSame v w n}
    (kept : Keeps same p q) (le : k ≤ n) :
    _root_.W2.Stream.recorded u.bytes cold p k = _root_.W2.Stream.recorded u.bytes init q k := by
  funext f
  exact propext ⟨recordsForward (u := u) kept.1 init le,recordsForward (u := u) kept.2 cold le⟩

#assert_proof_axioms Match.swap
#assert_proof_axioms Match.only
#assert_proof_axioms Match.stamp
#assert_proof_axioms Match.fromLeft
#assert_proof_axioms matchForward
#assert_proof_axioms recordsForward
#assert_proof_axioms records
#print axioms records
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
