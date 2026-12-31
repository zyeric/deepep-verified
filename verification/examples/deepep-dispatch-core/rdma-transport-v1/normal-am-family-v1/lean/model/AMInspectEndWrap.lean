import AMInspectEndSeven

/-! Two zero-bit checks on successive generations of the same
cell read the same mask from distinct, ordered writers. Both share
their own writer with the corresponding reader 1 lifecycle. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Join
open _root_.W2.Stream (Posting)
open CommVerify.EventGraph (Execution)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 33000000

local notation "client" => Independent.good
variable {m : Nat} {h : Provider client m} {done : Independent.good.Finished m}
    {z : Supplied Independent.payload Independent.fits h done}
    {p : Posting client} {F : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}

structure MaskWrap (z : Supplied Independent.payload Independent.fits h done)
    (p : Posting client) (F : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (x y : Checks p) : Prop where
  older : MixedReaders z p F Y 0 x
  newer : MixedReaders z p F Y 4 y
  location :
    let P := added z p (guarded Independent.payload h.cold p m) F
    P.address (.inr x) = P.address (.inr y)
  equal : Y.readValue (.inr x) = Y.readValue (.inr y)
  distinct : Y.readsFrom (.inr x) ≠ Y.readsFrom (.inr y)
  co : Y.coherence (Y.readsFrom (.inr x)) (Y.readsFrom (.inr y))
  hazard : Y.cause (.inr x) (Y.readsFrom (.inr y))
  ordered : Y.cause (.inr x) (.inr y)

theorem mixedWrap (fixed0 : OnGraph z) (joined0 : Unified z p F Y) :
    ∃ x y, MaskWrap z p F Y x y := by
  obtain ⟨x,old⟩ := mixedAt fixed0 joined0 (by decide : 0 < 5)
  obtain ⟨y,next⟩ := mixedAt fixed0 joined0 (by decide : 4 < 5)
  have valid := joined0.actual
  have bound := joined0.binds
  have run := joined0.run
  have addr := (checkAddress_iff bound run old.key next.key).mpr ⟨rfl,rfl,rfl,rfl⟩
  have different : Y.readsFrom (.inr x) ≠ Y.readsFrom (.inr y) := by
    intro eq
    have num := ((checkRF_iff valid fixed0 bound run old.key next.key).mp eq).2.2.2
    exact (by decide : (0 : Nat) ≠ 4) num
  have first := checkRead valid fixed0 bound run x
  have last := checkRead valid fixed0 bound run y
  have prior := beforeReuse valid bound run old.key next.key rfl (by decide)
  have coherent := orderedMasks valid fixed0 bound run old.key next.key rfl prior
  refine ⟨x,y,old,next,addr,old.value.trans next.value.symm,different,?_,?_,
    valid.valid.causeTrans prior last.earlier⟩
  · rw [first.source,last.source]
    exact coherent
  rw [last.source]
  exact prior

theorem sevenMasks :
    ∃ m, ∃ h : Provider client m, ∃ first : First client m,
      let z := W2.Rise.model Independent.payload Independent.fits h first.1
      JoinedGraph z ∧ Online.packed client m = (m,.accepted) ∧
      Lookup.answer z.observers 0 1 0 6 (.x 7) = some 26 ∧
      ∀ p : Posting client, ∃ F Y, Unified z p F Y ∧ ∃ x y, MaskWrap z p F Y x y := by
  obtain ⟨m,h0,first,main,accepted,answer,_⟩ := seven
  refine ⟨m,h0,first,main,accepted,answer,?_⟩
  intro p
  obtain ⟨F,Y,joined0⟩ := main.united p
  exact ⟨F,Y,joined0,mixedWrap main.fixed joined0⟩

#assert_proof_axioms mixedWrap
#assert_proof_axioms sevenMasks
#print axioms sevenMasks
end Q1.Progress.Output.Dispatch.Late.Night.AM.Join
