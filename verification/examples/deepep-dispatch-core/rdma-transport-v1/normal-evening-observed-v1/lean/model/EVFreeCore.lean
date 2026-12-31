import EVSourceReads
import EVRows

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open EveningC (Read readOf)
open EveningC.SerialCut (prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 720000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t k : Nat}


variable {i j : Event p} {r0 w w' : Carrier z p} {Z : Execution (Carrier z p) Nat}
local notation "rule" => Join.guarded u h.cold p m
local notation "sch" => _root_.W2.Stream.trace u.bytes h.cold p
local notation "PG" => added z p rule H
local notation "PC" => _root_.W2.Mask.program PG (Live z p k)
local notation "YC" => _root_.W2.Mask.execution Y (Live z p k)
local notation "base" => EveningC.SerialCut.program sch

/-- These two lemmas separate the finite graph argument from the physical
write inventory. No observed values, RF or coherence from a comparison
execution occur in either premise. -/
theorem sourceAlternative (g : Join.Recorded z p H Y)
    (hit : Match z p i r0) (rd : (PG).access r0 = .read) :
    Match z p ((sch).fromWrite i) (Y.readsFrom r0) ∧
    (PG).programOrder (Y.readsFrom r0) r0 := by
  have typed := (label rule H hit).trans rd
  have src := (g.actual.data _ _ hit typed).2
  rw [(g.run.exactRun.full.reads i typed).source] at src
  exact ⟨src,SourceReads.directRead g hit rd⟩

theorem separatedByOrder (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z)
    (order : ∀ {i j : Event p} {a b : Carrier z p}, Match z p i a → Match z p j b →
      localOrder base i j → Live z p k b → Z.cause a b)
    (hit : Match z p i r0) (live : Live z p k r0) (rd : (PG).access r0 = .read)
    (left : Match z p j w) (wr : (PC).access w = .write)
    (same : (PC).address w = (PC).address r0) :
    w = Y.readsFrom r0 ∨ Z.coherence w (Y.readsFrom r0) ∨ Z.cause r0 w := by
  obtain ⟨src,po⟩ := sourceAlternative g hit rd
  have seen := g.past k _ _ (g.actual.valid.programOrderCausal po) live
  obtain ⟨inside0,write⟩ := _root_.W2.Mask.wr.mp wr
  have typed := (label rule H hit).trans rd
  have wt := (label rule H left).trans write
  have eq : (sch).addr j = (sch).addr i := (sameAddress g.binds g.run left hit).mpr same
  have hist := (_root_.W2.Stream.spans u.bytes h.cold p).spans i typed
  rcases hist.separated j wt eq with exact0|early|late
  · exact .inl ((Join.identity fixed0 left src).mp exact0)
  · have key := eq.trans hist.alias.symm
    have edge := order left src ⟨early,key,.inl ⟨wt,.inr hist.writer⟩⟩ seen
    have stored : (PC).access (Y.readsFrom r0) = .write :=
      _root_.W2.Mask.wr.mpr ⟨seen,g.actual.valid.rfIsWrite rd⟩
    exact .inr (.inl (ok.causalWritesCoherent wr stored
      ((sameAddress g.binds g.run left src).mp key) edge))
  exact .inr (.inr (order hit left ⟨late,eq.symm,.inr ⟨typed,wt⟩⟩ inside0))

theorem forcedByOrder (fixed0 : OnGraph z) (g : Join.Recorded z p H Y)
    (ok : Consistent PC Z)
    (order : ∀ {i j : Event p} {a b : Carrier z p}, Match z p i a → Match z p j b →
      localOrder base i j → Live z p k b → Z.cause a b)
    (hit : Match z p i r0) (live : Live z p k r0) (rd : (PG).access r0 = .read)
    (coverage : ∀ w, (PG).access w = .write → (PG).address w = (PG).address (Y.readsFrom r0) →
      (∃ j, Match z p j w) ∨ ((PG).initializes w ∧ ¬ (PG).initializes (Y.readsFrom r0))) :
    Z.readsFrom r0 = Y.readsFrom r0 ∧ Z.readValue r0 = Y.readValue r0 ∧
      Z.cause (Y.readsFrom r0) r0 := by
  have po := SourceReads.directRead g hit rd
  have seen := g.past k _ _ (g.actual.valid.programOrderCausal po) live
  have cause := ok.programOrderCausal ⟨seen,live,po⟩
  have read : (PC).access r0 = .read := _root_.W2.Mask.rd.mpr ⟨live,rd⟩
  have src : Z.readsFrom r0 = Y.readsFrom r0 := by
    apply ok.readsFromUnique read cause
    intro w wr same
    obtain ⟨inside0,write⟩ := _root_.W2.Mask.wr.mp wr
    have key := same.trans (g.actual.valid.rfSameAddress rd).symm
    rcases coverage w write key with ⟨j,left⟩|⟨init,regular⟩
    · exact separatedByOrder fixed0 g ok order hit live rd left wr same
    exact .inr (.inl (ok.initializationCoherent wr
      (_root_.W2.Mask.wr.mpr ⟨seen,g.actual.valid.rfIsWrite rd⟩) key
      ⟨inside0,init⟩ (fun bad => regular bad.2)))
  exact ⟨src,(ok.valueAgreement read).trans
    ((congrArg (PC).writeValue src).trans (g.actual.valid.valueAgreement rd).symm),cause⟩

#assert_proof_axioms sourceAlternative
#assert_proof_axioms separatedByOrder
#assert_proof_axioms forcedByOrder
#print axioms forcedByOrder
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
