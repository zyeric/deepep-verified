import AMPullback

/-! Membership on the logical side and on the provider side can have
different onset cuts. A common later cut exists for each finite pair
without any global bound on the clocks. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Event Posting Issue byCut)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {X : Execution (Event p) Nat} {i j : Event p} {e f : z.source.g.E}
    (tick : Issue v → Nat)
local notation "alt" => raw u.bytes h.cold p tick
local notation "live" => W2.Full.prefixAt z

theorem laterPair (fixed0 : OnGraph z) (a : Image p z.source i e) :
    ∃ m, ∀ k, m ≤ k → byCut alt k i ∧ live k e := by
  cases a with
  | rd a =>
    refine ⟨max n (a.readTick+1),?_⟩
    intro k le
    have gates := a.gates z p tick fixed0.base.endpoint fixed0.host k
    have here := gates.readAt.mpr (Nat.le_trans (Nat.le_max_right _ _) le)
    exact ⟨here,gates.sample.mpr ⟨here,fun _ _ => Nat.le_trans (Nat.le_max_left _ _) le⟩⟩
  | wr a =>
    refine ⟨max (a.writeTick tick+1) (a.storeTick+1),?_⟩
    intro k le
    have gates := a.gates z p tick fixed0.base.endpoint fixed0.host k
    exact ⟨gates.writeAt.mpr (Nat.le_trans (Nat.le_max_left _ _) le),
      gates.device.mpr (Nat.le_trans (Nat.le_max_right _ _) le)⟩

def Agrees (z : Supplied u fit h done) (p : Posting v) (X : Execution (Event p) Nat) :=
  ∀ i j e f, Image p z.source i e → Image p z.source j f →
    X.cause i j → z.source.g.x.cause e f

theorem carries_iff (fixed0 : OnGraph z) :
    (∀ k, Carries z p X tick k) ↔ Agrees z p X := by
  constructor
  · intro all i j e f a b edge
    obtain ⟨l,left⟩ := laterPair tick fixed0 a
    obtain ⟨r,right⟩ := laterPair tick fixed0 b
    obtain ⟨a0,a1⟩ := left _ (Nat.le_max_left l r)
    obtain ⟨b0,b1⟩ := right _ (Nat.le_max_right l r)
    exact (all _ i j e f a b a1 b1 ⟨a0,b0,edge⟩).2.2
  intro all k i j e f a b ei fj edge
  exact ⟨ei,fj,all i j e f a b edge.2.2⟩

#assert_proof_axioms laterPair
#assert_proof_axioms carries_iff
#print axioms carries_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
