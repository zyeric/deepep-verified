import NWCarry

/-! Consistency with inherited sends. A return to data uses a strictly
separating native cut and the original physical cell order. It need not
reflect other paths between data events. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
open CommVerify.EventGraph (Execution Consistent)
open Q1.Progress.Evening (Provider)
open _root_.W2.Stream (Posting)
open Entrance Channel FieldOrder Join
open EveningC (Read)
open Pulse (Node Writes Reads clock key source)
open CommVerify.EventGraph (Program)
open _root_.W2.Mask (Past Backed)
set_option maxRecDepth 2304
set_option maxHeartbeats 195000
set_option pp.maxSteps 480

variable {B : Launch} {v : Pair.Trace B} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E}
    {Y : Execution (Carrier z p) Nat} {a b r : Node}


local notation "pub0" => carry z p H
local notation "obs0" => observe z p H
local notation "view0" => slice z p
local notation "carried" => Fuse.execution Y (Pulse.run v n) pub0 obs0
local notation "program0" => Fuse.program (base z p H) (Pulse.code v n) pub0 obs0

theorem carryOccurs (fixed0 : OnGraph z) {e : Carrier z p} (pub : pub0 e a) :
    (Pulse.code v n).access a = .write ∧ ∀ k, Pulse.live v n k a → Live z p k e := by
  obtain ⟨wr,t,start,_,le⟩ := pub
  exact ⟨Pulse.wr.mpr wr,fun k seen =>
    Join.grows (p := p) fixed0 (Nat.le_trans le seen.1) e start.2.1⟩

theorem weaker {A C D E : Type} {P : Program A D Nat} {Q : Program C E Nat}
    {L K : A → C → Prop} {R : C → A → Prop} {Z : Execution (A ⊕ C) Nat}
    (ok : Consistent (Fuse.program P Q K R) Z) (le : ∀ a b, L a b → K a b) :
    Consistent (Fuse.program P Q L R) Z := by
  refine ⟨ok.rfIsWrite,ok.rfSameAddress,ok.valueAgreement,?_,ok.directSyncCausal,
    ok.causeTrans,ok.causeIrrefl,ok.coherenceTyped,ok.coherenceTrans,ok.coherenceIrrefl,
    ok.coherenceTotal,ok.causalWritesCoherent,ok.initializationCoherent,?_⟩
  · rintro (a|x) (b|y) po <;> apply ok.programOrderCausal
    · exact po
    · exact le a y po
    · exact po
    exact po
  intro i j path bad
  apply ok.noCommunicationCycle path
  cases bad with
  | readsFrom rd => exact .readsFrom rd
  | fromRead rd co => exact .fromRead rd co

section Native
local notation "model0" => W2.Rise.model u fit h done
local notation "inherited" f:arg => carry model0 p f
local notation "reads0" f:arg => observe model0 p f
local notation "mix0" f:arg y:arg => Fuse.execution y (Pulse.run v n) (inherited f) (reads0 f)

theorem carryReturns {J : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p J Z)
    (a w r b) (pub : (inherited J) a w) (rf : source v r = w) (obs : (reads0 J) r b) :
    Z.cause (Fuse.anchor J a) b := by
  obtain ⟨_,q,start,_,le⟩ := pub
  have lt := (Pulse.backed h.words obs.1).2.2.2
  rw [rf] at lt
  have lo : Live model0 p (clock q) (Fuse.anchor J a) := earlier fixed0 g start.2.1
  have hi : ¬ Live model0 p (clock q) b :=
    fun hit => Nat.not_le.mpr (Nat.lt_of_le_of_lt le lt) (obs.2.1 _ hit)
  obtain ⟨_,x,op,eq⟩ := sourceCell fixed0 g start.2.2
  obtain ⟨_,y,op',rfl⟩ := targetCell fixed0 g obs.2.2
  rw [eq] at lo ⊢
  exact Fuse.nodes fixed0 g x y op op' (clock q) lo hi

theorem carryAttached {J : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p J Z) :
    Fuse.Extra (base model0 p J) Z (Pulse.code v n) (Pulse.run v n) (inherited J) (reads0 J)
      (Live model0 p) (Pulse.live v n) (Fuse.anchor J) :=
  Fuse.attached fixed0 g (Pulse.valid h.words)
    (fun _ _ => and_congr Pulse.rd.symm Iff.rfl)
    (Pulse.atCut h.words) (Pulse.early h.words) Pulse.coEarly
    (fun _ _ => carryOccurs fixed0) (fun _ _ => used) (carryReturns fixed0 g)

theorem carrySeries {J : Checks p → (model0).source.g.E} {Z : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Recorded model0 p J Z) :
    Receipt.Series (code model0 p J) (mix0 J Z) (slice model0 p) := by
  have extra := carryAttached fixed0 g
  have good : Consistent (code model0 p J) (mix0 J Z) :=
    weaker (P := base model0 p J) (Q := Pulse.code v n) (L := publish model0 p J)
      (K := (inherited J)) (R := (reads0 J)) (Z := (mix0 J Z)) extra.valid (fun _ _ => carries)
  exact ⟨good,extra.past,fun k => (_root_.W2.Mask.exactRestriction good).mpr (extra.backed k)⟩

end Native

#assert_proof_axioms carryOccurs
#assert_proof_axioms weaker
#assert_proof_axioms carryReturns
#assert_proof_axioms carryAttached
#assert_proof_axioms carrySeries
#print axioms carrySeries
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.WireBridge
