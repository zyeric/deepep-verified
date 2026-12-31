import EVSourceReads

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Program Consistent)
open CommVerify.EventGraph
open _root_.W2.Stream (Posting Event Issue active byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b : Carrier z p} {i j : Event p}

namespace SourceReads
local notation "guard0" => Join.guarded u h.cold p n
local notation "code0" => added z p guard0 H

open SourceOrder SourceVisit
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC (Read)
open _root_.W2.Mask (exactRestriction)
variable {Z : Execution (Carrier z p) Nat} {d : D} {x : Visit v d n}
    {f : F} {key : Channel.Key} {t : Nat}

theorem validAt (g : Join.Recorded z p H Y) (ok : Consistent code0 Z)
    (rf : Z.readsFrom = Y.readsFrom) (k : Nat) :
    Consistent (_root_.W2.Mask.program code0 (Live z p k))
      (_root_.W2.Mask.execution Z (Live z p k)) := by
  have old := (exactRestriction g.actual.valid).mp (g.actual.restriction k)
  apply (exactRestriction ok).mpr
  intro r live rd
  rw [rf]
  exact old r live rd

theorem keepAction (ok : Consistent code0 Z)
    (old : Action z p H Y i j a b t) : Action z p H Z i j a b t := by
  obtain ⟨l,r,edge,diff,po,_,times⟩ := old
  have ca := ok.programOrderCausal po
  refine ⟨l,r,edge,diff,po,ca,fun k => ⟨(times k).1,?_⟩⟩
  constructor
  · exact fun c => (times k).1.mp ⟨c.1,c.2.1,po⟩
  intro lt
  have hit := (times k).1.mpr lt
  exact ⟨hit.1,hit.2.1,ca⟩

theorem alsoActions (ok : Consistent code0 Z)
    (old : Actions z p H Y x) : Actions z p H Z x :=
  ⟨fun f => ⟨keepAction ok (old.1 f).1,keepAction ok (old.1 f).2⟩,
    fun t => keepAction ok (old.2.1 t),
    fun w => ⟨keepAction ok (old.2.2.1 w).1,keepAction ok (old.2.2.1 w).2⟩,
    fun t f used => keepAction ok (old.2.2.2 t f used)⟩

theorem keepBytes (g : Join.Recorded z p H Y) (ok : Consistent code0 Z)
    (rf : Z.readsFrom = Y.readsFrom) (m : ∃ i, Match z p i b)
    (old : BytesAt z p H Y x f key a b t) : BytesAt z p H Z x f key a b t := by
  obtain ⟨i,hit⟩ := m
  obtain ⟨l,r,rd,cuts,bytes⟩ := old
  have new := recovers g ok rf hit rd
  refine ⟨l,r,new,?_,?_⟩
  · exact fun k => (retained_iff (validAt g ok rf k) new).trans
      ((retained_iff (g.actual.restriction k) rd).symm.trans (cuts k))
  intro j
  have eq := new.loaded.trans rd.loaded.symm
  exact ⟨(bytes j).1,(bytes j).2.1,by rw [eq];exact (bytes j).2.2⟩

theorem alsoPacket (g : Join.Recorded z p H Y) (ok : Consistent code0 Z)
    (rf : Z.readsFrom = Y.readsFrom) (x : Visit v d n) : Packet z p H Z x := by
  have old := SourceVisit.packet g x
  let mem (s : Direct.Stage) : Channel.Port v n := ⟨d,x,.data s⟩
  let work (f : F) : Channel.Port v n := ⟨d,x,.work f⟩
  refine ⟨keepBytes g ok rf ⟨(probe x p).val,rfl⟩ old.1,fun f => ⟨?_,?_⟩,fun t => ?_⟩
  · exact keepBytes g ok rf ⟨(mem (.rdma f)).rd p,Channel.Image.rd (mem (.rdma f))⟩ (old.2.1 f).1
  · exact keepBytes g ok rf ⟨(work f).rd p,Channel.Image.rd (work f)⟩ (old.2.1 f).2
  exact keepBytes g ok rf ⟨(mem (.slot t)).rd p,Channel.Image.rd (mem (.slot t))⟩ (old.2.2 t)

/-- Every check, even a skipped one, still binds its original writer,
    cut and branch. This statement does not assert Recorded for Z. -/
theorem alsoCheck (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent code0 Z) (rf : Z.readsFrom = Y.readsFrom) (q : Checks p) :
    Z.readValue (.inr q) = Y.readValue (.inr q) ∧
      Read code0 Z (.inr q) (.inl (H q)) (Y.readValue (.inr q)) ∧
      ∀ k, Read (_root_.W2.Mask.program code0 (Live z p k))
        (_root_.W2.Mask.execution Z (Live z p k)) (.inr q)
          (.inl (H q)) (Y.readValue (.inr q)) ↔ Live z p k (.inr q) := by
  have old := checkRead g.actual fixed0 g.binds g.run q
  have val := old.loaded
  rw [← val] at old
  have keep := recovers g ok rf (a := .inr q) (i := q.val) rfl old
  exact ⟨keep.loaded,keep,fun k => retained_iff (validAt g ok rf k) keep⟩

#assert_proof_axioms validAt
#assert_proof_axioms keepAction
#assert_proof_axioms alsoActions
#assert_proof_axioms keepBytes
#assert_proof_axioms alsoPacket
#assert_proof_axioms alsoCheck
#print axioms alsoPacket
end SourceReads
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
