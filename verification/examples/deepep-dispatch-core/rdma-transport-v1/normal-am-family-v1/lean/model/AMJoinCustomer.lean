import AMJoinResult

/-! Two real generations, each with a selected and a skipped
reader. On one fixed augmented graph the selected visits reuse the
same network slot, staging buffer and receiver tile. The two skipped
reads have equal data, equal address and different RF. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open CommVerify.EventGraph (Execution Consistent)
open _root_.W2.Stream (Posting Event Issue active byCut)
open _root_.W2.Mask (Backed Past exactRestriction)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

variable {B : Launch} {v : Pair.Trace B} {n k l : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {F : Checks p → z.source.g.E} {i j : Event p} {a b : Carrier z p}

local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "obs" => raw u.bytes h.cold p Issue.start
local notation "orig" => ordered (EveningC.SerialCut.program sch) R
local notation "G" => added z p R F
local notation "Z" => combined z p X F
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution


open EveningC.Reuse (Access)
open CommVerify.DeepEP.Normal (F)
open Independent (good fits)
local notation "shared0" => Independent.payload
local notation "p0" => Posting.now good
variable {m : Nat} {h0 : Provider good m} {fin : Independent.good.Finished m}
    {z0 : Supplied Independent.payload Independent.fits h0 fin}
    {q : Posting good} {H : Checks q → z0.source.g.E} {Y : Execution (Carrier z0 q) Nat}

theorem numbered {x : Checks q} {j : Nat} (hit : MixedReaders z0 q H Y j x) :
    ∃ a : Visit good 0 m, EveningC.Identifies a.row 1 0 1 j ∧
      Life z0 q H Y a ∧ x ≠ probe a q ∧
      Y.readsFrom (.inr x) = Y.readsFrom (.inr (probe a q)) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,peer,ne,_,_,life0⟩ := hit.pair
  obtain ⟨_,_,key⟩ := peer.row
  have event : Access (Independent.good.channel 1) 0 0 1 j .metadata a.clock.inspect :=
    .inspect key.logged
  exact ⟨a,(identifiedProbe q event a).mpr key.named,life0,ne,peer.rf⟩

structure Repetition (z : Supplied Independent.payload Independent.fits h0 fin)
    (q : Posting good) (H : Checks q → z.source.g.E) (Y : Execution (Carrier z q) Nat)
    (a b : Visit good 0 m) : Prop where
  first : EveningC.Identifies a.row 1 0 1 0
  second : EveningC.Identifies b.row 1 0 1 4
  start : Life z q H Y a
  finalVisit : Life z q H Y b
  same : EveningC.Owner a.row b.row
  lt : a.row.item.point.index < b.row.item.point.index
  network : a.clock.wait < b.clock.pack ∧ ∀ f, Through z q Y a b .drain (.landing f)
  staging : a.clock.wait < b.clock.copy ∧ ∀ f, Through z q Y a b .drain (.fill f)
  tile : ∀ w, Through z q Y a b (.tile w) (.store w)
  skipped : ∃ x y, MaskWrap z q H Y x y ∧ x ≠ probe a q ∧ y ≠ probe b q ∧
    Y.readsFrom (.inr x) = Y.readsFrom (.inr (probe a q)) ∧
    Y.readsFrom (.inr y) = Y.readsFrom (.inr (probe b q))

theorem repetition (fixed0 : OnGraph z0) (proof : BasisGraph z0 q H Y) :
    ∃ a b, Repetition z0 q H Y a b := by
  obtain ⟨x,y,alias⟩ := mixedWrap fixed0 proof.toUnified
  obtain ⟨a,first,l,ne,left⟩ := numbered alias.older
  obtain ⟨b,second,r,diff,right⟩ := numbered alias.newer
  have both := proof.reuse 0 a b
  have own : EveningC.Owner a.row b.row :=
    ⟨first.channel.trans second.channel.symm,first.reader.trans second.reader.symm⟩
  have le := first.absolute
  have ge := second.absolute
  obtain ⟨before,_,route⟩ := both.input own.1 (first.sender.trans second.sender.symm)
    (by omega) (by omega)
  have later : a.row.item.point.index < b.row.item.point.index := by
    by_cases eq : a.row.item.point.index = b.row.item.point.index
    · have row := Direct.sameEntry own.1 own.2 eq
      rw [row] at le
      omega
    apply Nat.lt_of_not_ge
    intro no
    have after := EveningC.Reuse.stagingLine b.line a.line own.1.symm own.2.symm (by omega)
    have old := a.line.ordered
    have next := b.line.ordered
    omega
  exact ⟨a,b,first,second,l,r,own,later,⟨before,route⟩,both.buffer own later,both.tile own later,
    x,y,alias,ne,diff,left,right⟩

theorem populated :
    ∃ m, ∃ h : Provider good m, ∃ first : First good m,
      let z := W2.Rise.model shared0 fits h first.1
      Strength z ∧ Online.packed good m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∃ H Y, BasisGraph z p0 H Y ∧
      ∃ a b, Repetition z p0 H Y a b ∧
        (¬ ∃ W, ∀ p X, Eligible z p X → AllCuts z p0 W X) ∧
        ∀ p : Posting good, ∀ f : CommVerify.DeepEP.Normal.F,
          ∃ X T, Eligible z p X ∧ Eligible z p T ∧
            X.cause (probe a p).val (_root_.W2.Stream.load p a.issue f) ∧
            ¬ T.cause (probe a p).val (_root_.W2.Stream.load p a.issue f) ∧
            ∀ q : Posting good, ¬ ∃ W, AllOrder z q W X ∧ AllOrder z q W T := by
  obtain ⟨m,h0,first,old,accepted,answer,_⟩ := sevenMasks
  have strong := strengthen old.fixed.base.endpoint
  obtain ⟨H,Y,ok⟩ := fixedFirst strong
  obtain ⟨a,b,again⟩ := repetition old.fixed ok
  exact ⟨m,h0,first,strong,accepted,answer,H,Y,ok,a,b,again,
    fun all => ok.obstruction.mp all 0 a,fun p f => collide old.fixed.base.endpoint a f p⟩

#assert_proof_axioms numbered
#assert_proof_axioms repetition
#assert_proof_axioms populated
#print axioms populated
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
