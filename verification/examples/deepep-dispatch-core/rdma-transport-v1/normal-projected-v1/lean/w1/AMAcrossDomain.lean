import AMAcrossCause

/-! Exactly the retained non-inspections have a provider image.
This is a partial bijection on events. A port witnessing a writer
can be nonunique. Its write clock is distinct from its store clock. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
open CommVerify.EventGraph (Execution)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting byCut uniqueLabel)
open Q1.Progress.Evening (Provider)
open Entrance
open Cross (Match)
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

variable {B : Launch} {v w : Pair.Trace B} {n m : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Provider w m} {done : w.Finished m}
    {z : Supplied u fit h done} {cold : v.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i : Event p} {e : z.source.g.E}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}
local notation "old" => _root_.W2.Stream.trace u.bytes cold p

theorem inspectAcross {init : w.state 0 = Pair.initial B} {j : Event q}
    (a : Match u cold init n i j) (check : Channel.Inspects i) : Channel.Inspects j := by
  obtain ⟨d,c,s,r,k,t,act,rfl⟩ := check
  have eq : j = Channel.checkMask q d c s r k t := uniqueLabel q _ _ a.name.symm
  subst j
  have rd : _root_.W2.Open.Landing.access w d (.get c s r k .metadata t .mask) = .read :=
    a.access.symm.trans (Channel.inspections (n := 0) cold p u _
      ⟨d,c,s,r,k,t,act,rfl⟩).1
  rw [_root_.W2.Open.Landing.access] at rd
  split at rd
  · rename_i ok
    exact ⟨d,c,s,r,k,t,ok.1,rfl⟩
  contradiction

theorem Lift.domain (pair : Lift z n cold X Y) (fixed0 : OnGraph z) (i : Event p) :
    (∃ e, Projects z cold n q i e) ↔ byCut old n i ∧ ¬ Channel.Inspects i := by
  constructor
  · rintro ⟨e,j,a,im⟩
    exact ⟨a.left,fun check => (((fixed0.images q).domain j).mp ⟨e,im⟩).2 (inspectAcross a check)⟩
  rintro ⟨top,no⟩
  obtain ⟨j,a⟩ := pair.original.forward i top
  obtain ⟨e,im⟩ := ((fixed0.images q).domain j).mpr
    ⟨a.right.1,fun seen => no (inspectAcross a.swap seen)⟩
  exact ⟨e,j,a,im⟩

theorem Projects.key (a : Projects z cold n q i e) :
    ∃ key : Channel.Key, key.reached w m ∧ (program old).address i = key.logical ∧
      z.source.g.p.address e = key.provider z.source := by
  obtain ⟨j,hit,im⟩ := a
  obtain ⟨key,valid,l,r⟩ := Channel.nameOf (canonical u h.cold q).1 im
  exact ⟨key,valid,hit.location.trans l,r⟩

theorem Projects.gates (a : Projects z cold n q i e) (fixed0 : OnGraph z) :
    ∃ b : Channel.Port w m,
      ((program old).access i = .read ∧ e = b.read z.source ∧
        ∀ k, (byCut old k i ↔ b.readTick < k) ∧
          (W2.Full.prefixAt z k e ↔ byCut old k i ∧ b.ready k)) ∨
      ((program old).access i = .write ∧ e = b.write z.source ∧
        ∀ k, (byCut old k i ↔ b.writeTick q.tick < k) ∧
          (W2.Full.prefixAt z k e ↔ b.storeTick < k)) := by
  have ty := a.access
  obtain ⟨j,hit,im⟩ := a
  cases im with
  | rd b =>
    refine ⟨b,.inl ⟨ty.trans (b.physical z.source).1.read,rfl,?_⟩⟩
    intro k
    have g := b.gates z q q.tick fixed0.base.endpoint fixed0.host k
    exact ⟨(hit.stamp k).trans g.readAt,g.sample.trans (and_congr (hit.stamp k).symm Iff.rfl)⟩
  | wr b =>
    refine ⟨b,.inr ⟨ty.trans (b.physical z.source).1.write,rfl,?_⟩⟩
    intro k
    have g := b.gates z q q.tick fixed0.base.endpoint fixed0.host k
    exact ⟨(hit.stamp k).trans g.writeAt,g.device⟩

theorem Lift.range (pair : Lift z n cold X Y) (fixed0 : OnGraph z) (e : z.source.g.E) :
    (∃ i : Event p, Projects z cold n q i e) ↔
      ∃ b : Channel.Port w m,
        (e = b.read z.source ∧ b.readTick < n) ∨
        (e = b.write z.source ∧ b.writeTick q.tick < n) := by
  constructor
  · rintro ⟨i,a⟩
    obtain ⟨b,⟨_,eq,g⟩|⟨_,eq,g⟩⟩ := a.gates fixed0
    · exact ⟨b,.inl ⟨eq,(g n).1.mp a.inside⟩⟩
    exact ⟨b,.inr ⟨eq,(g n).1.mp a.inside⟩⟩
  rintro ⟨b,yes⟩
  have g := b.gates z q q.tick fixed0.base.endpoint fixed0.host n
  rcases yes with ⟨rfl,lt⟩|⟨rfl,lt⟩
  · obtain ⟨i,a⟩ := pair.original.backward _ (g.readAt.mpr lt)
    exact ⟨i,_,a,.rd b⟩
  obtain ⟨i,a⟩ := pair.original.backward _ (g.writeAt.mpr lt)
  exact ⟨i,_,a,.wr b⟩

#assert_proof_axioms inspectAcross
#assert_proof_axioms Lift.domain
#assert_proof_axioms Projects.key
#assert_proof_axioms Projects.gates
#assert_proof_axioms Lift.range
#print axioms Lift.domain
#print axioms Projects.gates
#print axioms Lift.range
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing
