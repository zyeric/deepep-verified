import AMCellIncomparable
import NWClients

/-! An obstruction visible in actual restrictions. The witnessing
logical execution can be chosen once for all observation clocks and
all cuts that contain the two pulls. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F XWord)
open CommVerify.EventGraph (Consistent)
open _root_.W2.Stream (Posting Issue Event byCut pull)
open EveningC.SerialCut (program)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

section Trial
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d : D} {u : DLayout.SharedInput B}
    {fit : ∀ d, Output.Evening.Fits B d} {h : Q1.Progress.Evening.Provider v n}
    {done : v.Finished n} {z : Supplied u fit h done} {p : Posting v}
    {C : (Issue v → Nat) → Prop} {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "prog" => ordered (program sch) R

def PullFailure (z : Supplied u fit h done) (p : Posting v) (a : Visit v d n) (f g : F)
    (C : (Issue v → Nat) → Prop) (R : Event p → Event p → Prop) :=
  ∃ X, Consistent (ordered (program (_root_.W2.Stream.trace u.bytes h.cold p)) R) X ∧
    Running z p R X ∧
    (∀ tick, C tick → (∀ k, MatchedCut z p tick R X k) ∧ CalendarAt u h.cold tick R X) ∧
    (X.cause (pull p a.issue f) (pull p a.issue g) ∨
      X.cause (pull p a.issue g) (pull p a.issue f)) ∧
    ∀ tick k, a.issue.start < k → ¬ Carries z p X tick k

theorem incomparableTrial (fixed0 : OnGraph z) (a : Visit v d n) (f g : F)
    (pair : IncomparablePulls z.source a f g) (sent : Delivers z p C R) :
    PullFailure z p a f g C R := by
  let left : Port v n := ⟨d,a,.work f⟩
  let right : Port v n := ⟨d,a,.work g⟩
  obtain ⟨_,_,distinct,noF,noG⟩ := pair
  have ne : left.rd p ≠ right.rd p := fun eq =>
    distinct (((fixed0.images p).exactPair _ _ _ _ (.rd left) (.rd right)).mp eq)
  have builds := ((delivers_iff p C fixed0).mp sent).1
  have safe := ((exactOrder p C fixed0).mp sent).1
  have trial : ∃ X, Consistent prog X ∧
      (X.cause (left.rd p) (right.rd p) ∨ X.cause (right.rd p) (left.rd p)) := by
    by_cases back : Chain R (right.rd p) (left.rd p)
    · obtain ⟨X,ok⟩ := sent.1
      exact ⟨X,ok,.inr (back.causal ok)⟩
    obtain ⟨X,ok,edge⟩ :=
      (possibleEdge_iff u h.cold builds safe (left.rd p) (right.rd p)).mpr ⟨ne,back⟩
    exact ⟨X,ok,.inl edge⟩
  obtain ⟨X,ok,edge⟩ := trial
  obtain ⟨running0,all⟩ := sent.2 X ok
  refine ⟨X,ok,running0,all,edge,?_⟩
  intro tick k early carry
  have gate (b : Port v n) (time : b.readTick = a.clock.copy) (open0 : b.ready k) :
      byCut (raw u.bytes h.cold p tick) k (b.rd p) ∧ W2.Full.prefixAt z k (b.read z.source) := by
    have api := b.gates z p tick fixed0.base.endpoint fixed0.host k
    have seen := api.readAt.mpr (time.symm ▸ (a.started ▸ early : a.clock.copy < k))
    exact ⟨seen,api.sample.mpr ⟨seen,open0⟩⟩
  obtain ⟨l,dl⟩ := gate left rfl (by intro _ eq; cases eq)
  obtain ⟨r,dr⟩ := gate right rfl (by intro _ eq; cases eq)
  rcases edge with lr|rl
  · exact noF (carry _ _ _ _ (.rd left) (.rd right) dl dr ⟨l,r,lr⟩).2.2
  exact noG (carry _ _ _ _ (.rd right) (.rd left) dr dl ⟨r,l,rl⟩).2.2
end Trial

open Independent

theorem sevenIncomparable :
    ∃ m, ∃ h : Q1.Progress.Evening.Provider good m, ∃ first : First good m,
      let z := W2.Rise.model Independent.payload fits h first.1
      Mapped z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ x : Issue good, x.start < m ∧ x.d = 0 ∧ x.r = 1 ∧ x.item.key Independent.B = (0,6) ∧
        ∃ a : Visit good x.d m, a.issue = x ∧ IncomparablePulls z.source a (.x 7) (.x 8) ∧
          ∀ p : Posting good, ∀ C : (Issue good → Nat) → Prop,
            (¬ ∃ T, Delivers z p C T ∧ AllDevice z p T) ∧
            ∀ R, Delivers z p C R → PullFailure z p a (.x 7) (.x 8) C R := by
  obtain ⟨m,h,first,main,accept,_,hit,_,all⟩ := Examples.seven
  let q := Posting.now good
  have ok := (_root_.W2.Stream.allCuts Independent.payload.bytes h.cold q).2.1 m
  obtain ⟨_,⟨_,field⟩,_⟩ := all m (Nat.le_refl _) q _ ok
  obtain ⟨e,inside,d,r,key,_,_⟩ := field
  obtain ⟨a,same⟩ := visit h.cold first.1 e.issue
  have ne : F.x 7 ≠ F.x 8 := fun eq => (by decide : (7 : XWord) ≠ 8) (F.x.inj eq)
  have pair := canonicalPulls Independent.payload fits h first.1 a (.x 7) (.x 8) ne
  have fixed0 := onGraph main
  refine ⟨m,h,first,canonicalMapped main,accept,hit,e.issue,Nat.lt_trans e.after inside,
    d,r,key,a,same,pair,?_⟩
  intro p C
  refine ⟨?_,fun _ sent => incomparableTrial fixed0 a (.x 7) (.x 8) pair sent⟩
  obtain ⟨l,r0,diff,forward,backward⟩ := pair
  exact incomparableBlocks fixed0 p C l r0 diff forward backward

#assert_proof_axioms incomparableTrial
#assert_proof_axioms sevenIncomparable
#print axioms incomparableTrial
#print axioms sevenIncomparable
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
