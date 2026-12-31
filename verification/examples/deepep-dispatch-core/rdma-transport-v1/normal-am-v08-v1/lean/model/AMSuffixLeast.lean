import AMAcrossLift

/-! Add the exact old cause on the matches to the necessary field
steps. The resulting least execution is independent of any prior
extension. One valid extension suffices to justify its consistency. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
open CommVerify.EventGraph (Execution Consistent)
open EveningC.SerialCut (program execution)
open _root_.W2.Stream (Event Posting byCut)
open Cross (Match SamePrefix InOrder)
set_option maxRecDepth 65536
set_option maxHeartbeats 17500000

variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i j : Event q} {a b : Event p}
    {X : Execution (Event p) Nat} {Y : Execution (Event q) Nat}

def Recorded (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (X : Execution (Event p) Nat)
    (i j : Event q) :=
  ∃ a b : Event p, Match u cold init n a i ∧ Match u cold init n b j ∧ X.cause a b

def edges (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (q : Posting w)
    (X : Execution (Event p) Nat) (i j : Event q) :=
  steps u init q i j ∨ Recorded u cold init n X i j

noncomputable def minimal (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (q : Posting w)
    (X : Execution (Event p) Nat) :=
  least (_root_.W2.Stream.trace u.bytes init q) (edges u cold init n q X)

local notation "old" => _root_.W2.Stream.trace u.bytes cold p
local notation "new" => _root_.W2.Stream.trace u.bytes init q
local notation "base" => steps u init q
local notation "prog" => ordered (program new) base
local notation "rel" => edges u cold init n q X
local notation "small" => minimal u cold init n q X

theorem Recorded.forced (hit : Recorded u cold init n X i j)
    (data : SamePrefix u cold init n X Y) : Y.cause i j := by
  obtain ⟨a,b,l,r,edge⟩ := hit
  exact (data.relations _ _ _ _ l r).2.1.mp edge

theorem below (data : SamePrefix u cold init n X Y) (ok : Consistent prog Y)
    (path : Chain rel i j) : Y.cause i j := by
  induction path with
  | edge e =>
    rcases e with step|copied
    · exact ok.programOrderCausal step
    exact copied.forced data
  | join _ _ l r => exact ok.causeTrans l r

theorem valid (data : SamePrefix u cold init n X Y) (ok : Consistent prog Y) :
    Consistent prog small :=
  AM.extend (_root_.W2.Stream.spans u.bytes init q)
    (fun _ _ step => Chain.edge (.inl step))
    (fun i j loc => (coverage u init q i j loc).enlarge (fun _ _ edge => .inl edge))
    (fun l r => .join l r)
    (fun i cycle => ok.causeIrrefl i (below data ok cycle))

theorem exactCause (data : SamePrefix u cold init n X Y) (ok : Consistent prog Y)
    (l : Match u cold init n a i) (r : Match u cold init n b j) :
    X.cause a b ↔ (small).cause i j :=
  ⟨fun edge => Chain.edge (.inr ⟨a,b,l,r,edge⟩),fun path =>
    (data.relations _ _ _ _ l r).2.1.mpr (below data ok path)⟩

theorem matched (data : SamePrefix u cold init n X Y) (ok : Consistent prog Y) :
    SamePrefix u cold init n X small := by
  have good := (FieldOrder.run u init q ok).1
  refine ⟨data.records,data.forward,data.backward,?_,?_⟩
  · intro a i l rd
    obtain ⟨src,word⟩ := data.reads a i l rd
    have get := good.reads i (l.access.symm.trans (_root_.W2.Mask.rd.mp rd).2)
    rw [get.source] at src
    rw [get.loaded] at word
    exact ⟨src,word⟩
  intro a i b j l r
  have pair := data.relations _ _ _ _ l r
  have cause := exactCause data ok l r
  have co : X.coherence a b ↔ (small).coherence i j := by
    have oldCo := pair.2.2.1
    rw [good.coherence] at oldCo
    exact oldCo
  exact ⟨pair.1,cause,co,fun k =>
    ⟨and_congr (l.stamp k) (and_congr (r.stamp k) cause),
      and_congr (l.stamp k) (and_congr (r.stamp k) co)⟩⟩

theorem clock (data : SamePrefix u cold init n X Y) :
    NoBack new small ↔ InOrder u cold n X := by
  constructor
  · intro time a b first last edge
    obtain ⟨i,l⟩ := data.forward a first
    obtain ⟨j,r⟩ := data.forward b last
    rw [l.rank,r.rank]
    exact time i j l.right.1 r.right.1 (Chain.edge (.inr ⟨a,b,l,r,edge⟩))
  intro order i j _ _ path
  change Chain rel i j at path
  apply path.coarse (s := new)
  rintro i j (step|⟨a,b,l,r,edge⟩)
  · have before := chronological u init q i j step
    unfold EveningC.SerialCut.prior EveningC.SerialCut.lt at before
    unfold stamp
    omega
  rw [← l.rank,← r.rank]
  exact order a b l.left r.left edge

#assert_proof_axioms Recorded.forced
#assert_proof_axioms below
#assert_proof_axioms valid
#assert_proof_axioms exactCause
#assert_proof_axioms matched
#assert_proof_axioms clock
#print axioms matched
#print axioms clock
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.Crossing.Suffix
