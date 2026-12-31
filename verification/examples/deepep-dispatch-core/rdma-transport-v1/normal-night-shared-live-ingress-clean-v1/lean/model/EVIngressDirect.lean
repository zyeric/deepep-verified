import EVByteSilence
import PMPrune

namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
open CommVerify.EventGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance Channel FieldOrder Join
open Definite

variable {B : Launch} {v : Pair.Trace B} {n k : Nat} {p : Posting v}
variable (u : DLayout.SharedInput B) (fit : ∀ d, Output.Evening.Fits B d)
    (h : Provider v n) (done : v.Finished n)
local notation "model0" => W2.Rise.model u fit h done
local notation "visible0" => Definite.Joined model0 p (Exposed u fit h done)
local notation "live0" => Live model0 p
local notation "actor0" => Carrier model0 p
local notation "cutP" => _root_.W2.Mask.program
local notation "cutY" => _root_.W2.Mask.execution

/-- A release/acquire or program-order explanation cannot supply
    any incoming edge at an unexposed ingress event of this cut.
    Absence of a path covers arbitrary intermediate occurrences. -/
theorem noIncomingPath {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (r : actor0) (out : dormant u fit h done p r) :
    ∀ a, ¬ ((cutY Y (live0 k))).cause a r ∧ ¬ ((cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k))).programOrder a r ∧
      ¬ Prune.Sync (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Y.readsFrom a r ∧ ¬ Prune.Path (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Y.readsFrom a r := by
  intro a
  have gone : ¬ ((cutY Y (live0 k))).cause a r :=
    fun hit => noTail u fit h done fixed0 g a r hit.2.2 out
  have path : ¬ Prune.Path (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) Y.readsFrom a r :=
    fun c => gone (Prune.forced (g.actual.restriction k) c)
  exact ⟨gone,fun edge => path (.po edge),fun sync => path (.sync sync),path⟩

/-- Consequence at a fixed RF, with the original restriction itself
    as the common counterexample for every incoming candidate. -/
theorem cannotForce {H : Checks p → (model0).source.g.E} {Y : Execution (Carrier model0 p) Nat}
    (fixed0 : OnGraph model0) (g : Join.Recorded model0 p H Y)
    (k : Nat) (r : actor0) (out : dormant u fit h done p r) :
    ∃ U, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) U ∧ U.readsFrom=Y.readsFrom ∧ U.readValue=Y.readValue ∧
      U.coherence=((cutY Y (live0 k))).coherence ∧ Enforces u fit h done p H k U ∧
      (∀ a, ¬ U.cause a r) ∧
      ∀ a, ¬ (∀ T, Consistent (cutP (added model0 p (Join.guarded u h.cold p n) H) (live0 k)) T → T.readsFrom=Y.readsFrom → T.cause a r) := by
  have ok := g.actual.restriction k
  have absent := noIncomingPath u fit h done fixed0 g k r out
  exact ⟨(cutY Y (live0 k)),ok,rfl,rfl,rfl,
    (Definite.preserves u fit h done fixed0 g ok).mp (fun _ _ e => e),
    fun a => (absent a).1,fun a all => (absent a).1 (all (cutY Y (live0 k)) ok rfl)⟩

#assert_proof_axioms noIncomingPath
#assert_proof_axioms cannotForce
#print axioms cannotForce
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.ByteFace
