import AMCellIncomparable
import AMRobustTest

/-! Landing order in the canonical graph and packing order in the stream
are distinct observations. Both observations are independent of every
deposit clock, even on a proper prefix of a completed run. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Issue byCut pack)
open Q1.Progress.Evening (Provider)
open Entrance FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
local notation "maskX" => _root_.W2.Mask.execution
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {d d' : D}

section Physical
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done

theorem landingCause_iff (a : Visit v d n) (b : Visit v d' n) (f g : F) :
    (model0).source.g.x.cause (((model0).source.m d).writer a.row (.rdma f))
      (((model0).source.m d').writer b.row (.rdma g)) ↔ a.clock.land < b.clock.land := by
  apply (cellCause_iff u fit h done
    ((EveningC.Reference.mapping v d n).writer a.row (.rdma f))
    ((EveningC.Reference.mapping v d' n).writer b.row (.rdma g))).trans
  change EveningC.SerialCut.lt
    (EveningC.Reference.time h.cold ((EveningC.Reference.mapping v d n).writer a.row (.rdma f)))
    (EveningC.Reference.time h.cold ((EveningC.Reference.mapping v d' n).writer b.row (.rdma g))) ↔ _
  rw [EveningC.Reference.writeTime,EveningC.Reference.writeTime]
  change EveningC.SerialCut.lt (2*(EveningC.Reference.clock h.cold a.row).land,0)
    (2*(EveningC.Reference.clock h.cold b.row).land,0) ↔ _
  rw [EveningC.Reference.ofLine (cold := h.cold) a.line,
    EveningC.Reference.ofLine (cold := h.cold) b.line]
  unfold EveningC.SerialCut.lt
  omega

theorem packSends_iff (p : Posting v) (a : Visit v d n) (b : Visit v d' n) (f g : F) :
    Sends p (model0).source (pack p a.issue f) (pack p b.issue g) ↔
      a.clock.land < b.clock.land := by
  let left : Port v n := ⟨_,a,.data (.rdma f)⟩
  let right : Port v n := ⟨_,b,.data (.rdma g)⟩
  have fx := canonicalFixed u fit h done p
  have iff := landingCause_iff u fit h done a b f g
  constructor
  · rintro ⟨i,j,l,r,edge⟩
    have ai := (fx.exactPair _ _ _ _ l (.wr left)).mp rfl
    have bj := (fx.exactPair _ _ _ _ r (.wr right)).mp rfl
    rw [ai,bj] at edge
    exact iff.mp edge
  intro lt
  exact ⟨_,_,.wr left,.wr right,iff.mpr lt⟩
end Physical

section Logical
variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) (a : Visit v d n) (b : Visit v d' n) (f g : F)

theorem packStamp (tick : Issue v → Nat) :
    stamp (raw u.bytes cold p tick) (pack p a.issue f) = a.clock.pack :=
  (logicalClock a u cold p tick (.rdma f)).2

theorem packRobust_iff (C : (Issue v → Nat) → Prop) :
    RobustFor u cold p C (pack p a.issue f) (pack p b.issue g) ↔
      ((∃ t, C t) → a.clock.pack ≤ b.clock.pack) := by
  constructor
  · rintro ok ⟨t,mt⟩
    have le := ok t mt
    rw [packStamp u cold p a f,packStamp u cold p b g] at le
    exact le
  intro ordered0 t mt
  rw [packStamp u cold p a f,packStamp u cold p b g]
  exact ordered0 ⟨t,mt⟩
end Logical

variable {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n}
    (z : Supplied u fit h done) (p : Posting v) (a : Visit v d n) (b : Visit v d' n) (f g : F)
local notation "src0" => pack p a.issue f
local notation "dst0" => pack p b.issue g

structure LandingReverse : Prop where
  edge : Sends p z.source src0 dst0
  reverse : ∀ t, stamp (raw u.bytes h.cold p t) dst0 < stamp (raw u.bytes h.cold p t) src0
  forbidden : ∀ C : (Issue v → Nat) → Prop, (∃ t, C t) → ¬ RobustFor u h.cold p C src0 dst0
  read : ¬ Robust u h.cold p src0 dst0
  delay : ¬ StrictRobust u h.cold p src0 dst0
  window : ¬ MaxRobust u h.cold p src0 dst0
  together : ∃ e e', Image p z.source src0 e ∧ Image p z.source dst0 e' ∧
    ∀ t k,
      let live := byCut (raw u.bytes h.cold p t) k
      live src0 ∧ live dst0 ∧ (maskX z.source.g.x (W2.Full.prefixAt z k)).cause e e' ↔
        b.clock.land < k

theorem reverseLanding (main : Endpoint (W2.Rise.model u fit h done))
    (land : a.clock.land < b.clock.land) (back : b.clock.pack < a.clock.pack) :
    LandingReverse (W2.Rise.model u fit h done) p a b f g := by
  have banned (C : (Issue v → Nat) → Prop) (yes : ∃ t, C t) :
      ¬ RobustFor u h.cold p C src0 dst0 :=
    fun ok => Nat.not_le_of_lt back ((packRobust_iff u h.cold p a b f g C).mp ok yes)
  refine ⟨(packSends_iff u fit h done p a b f g).mpr land,?_,banned,
    banned _ ⟨_,(startDelay p).byRead⟩,banned _ ⟨_,startDelay p⟩,
    banned _ ⟨_,(startStrict u h.cold p).1⟩,?_⟩
  · intro t
    rw [packStamp u h.cold p b g,packStamp u h.cold p a f]
    exact back
  let left : Port v n := ⟨_,a,.data (.rdma f)⟩
  let right : Port v n := ⟨_,b,.data (.rdma g)⟩
  refine ⟨_,_,.wr left,.wr right,?_⟩
  intro t k live
  let q := W2.Rise.model u fit h done
  have host := canonicalHost u fit h done
  have la := (logicalGates a u h.cold p t (.rdma f) k).2
  have lb := (logicalGates b u h.cold p t (.rdma g) k).2
  have da := (deviceGates a q main host (.rdma f) k).2
  have db := (deviceGates b q main host (.rdma g) k).2
  refine ⟨fun seen => db.mp seen.2.2.2.1,?_⟩
  intro early
  have ord := a.line.ordered
  have ea : a.clock.pack < k := by omega
  exact ⟨la.mpr ea,lb.mpr (Nat.lt_trans back ea),da.mpr (Nat.lt_trans land early),
    db.mpr early,(landingCause_iff u fit h done a b f g).mpr land⟩

#assert_proof_axioms landingCause_iff
#assert_proof_axioms packSends_iff
#assert_proof_axioms packStamp
#assert_proof_axioms packRobust_iff
#assert_proof_axioms reverseLanding
#print axioms packSends_iff
#print axioms packRobust_iff
#print axioms reverseLanding
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
