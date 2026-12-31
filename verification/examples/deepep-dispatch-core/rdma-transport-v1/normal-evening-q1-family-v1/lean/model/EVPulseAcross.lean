import EVPulseStatus

/-! Two different horizons may have different continuations. The mask
leaves arbitrary RF slots on nonreads untouched. Preserve all interpreted
data but do not demand equality of those unused function slots. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open CommVerify.EventGraph (Access)
open WireLog
set_option maxRecDepth 16384
set_option maxHeartbeats 7000000
variable {B : Launch} {v u : Pair.Trace B} {k m n : Nat} {a b : Node}

noncomputable abbrev atProgram (v : Pair.Trace B) (n k : Nat) :=
  _root_.W2.Mask.program (code v n) (live v n k)
abbrev atRun (v : Pair.Trace B) (n k : Nat) :=
  _root_.W2.Mask.execution (run v n) (live v n k)

theorem activeRequest (le : k ≤ n) :
    (atProgram v n k).access a = .read ↔ Reads v k a := by
  rw [_root_.W2.Mask.rd,rd,readAt (n := n) le]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,.inr h.2⟩,h.2⟩⟩

theorem activeSignal (le : k ≤ n) :
    (atProgram v n k).access a = .write ↔ Writes v k a := by
  rw [_root_.W2.Mask.wr,wr,writeAt (n := n) le]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,.inl h.2⟩,h.2⟩⟩

private theorem eqAccess {x y : Access} (r : x = .read ↔ y = .read)
    (w : x = .write ↔ y = .write) : x = y := by
  cases x <;> cases y <;> simp_all

/-- No validity premise is needed. A missing source remains missing
in the second prefix even if either longer trace later changes. -/
structure Agreement (v : Pair.Trace B) (n : Nat) (u : Pair.Trace B) (m k : Nat) : Prop where
  steps : ∀ j : Fin k, stepAt v j = stepAt u j
  snapshots : ∀ i, i ≤ k → cutAt v i = cutAt u i
  domain : ∀ a, live v n k a ↔ live u m k a
  access : ∀ a, (atProgram v n k).access a = (atProgram u m k).access a
  address : ∀ a, (atProgram v n k).address a = (atProgram u m k).address a
  init : ∀ a, (atProgram v n k).initializes a ↔ (atProgram u m k).initializes a
  release : ∀ a, (atProgram v n k).release a ↔ (atProgram u m k).release a
  acquire : ∀ a, (atProgram v n k).acquire a ↔ (atProgram u m k).acquire a
  scope : ∀ a b, (atProgram v n k).scopeCompatible a b ↔ (atProgram u m k).scopeCompatible a b
  order : ∀ a b, (atProgram v n k).programOrder a b ↔ (atProgram u m k).programOrder a b
  writes : ∀ a, (atProgram v n k).access a = .write →
    (atProgram v n k).writeValue a = (atProgram u m k).writeValue a
  requests : ∀ a, (atProgram v n k).access a = .read →
    (atRun v n k).readsFrom a = (atRun u m k).readsFrom a ∧
    (atRun v n k).readValue a = (atRun u m k).readValue a
  co : (atRun v n k).coherence = (atRun u m k).coherence
  cause : (atRun v n k).cause = (atRun u m k).cause

private theorem coPair (le : k ≤ n) :
    (atRun v n k).coherence a b ↔ Writes v k a ∧ Writes v k b ∧
      key a = key b ∧ clock a < clock b := by
  rw [writeAt (n := n) le,writeAt (n := n) le]
  exact ⟨fun e => ⟨⟨e.1.1,e.2.2.1⟩,⟨e.2.1.1,e.2.2.2.1⟩,e.2.2.2.2⟩,
    fun e => ⟨⟨e.1.1,.inl e.1.2⟩,⟨e.2.1.1,.inl e.2.1.2⟩,e.1.2,e.2.1.2,e.2.2⟩⟩

private theorem rfPair (le : k ≤ n) :
    (atRun v n k).cause a b ↔ live v n k a ∧ Reads v k b ∧ source v b = a := by
  rw [readAt (n := n) le]
  exact ⟨fun e => ⟨e.1,⟨e.2.1.1,e.2.2.1⟩,e.2.2.2⟩,
    fun e => ⟨e.1,⟨e.2.1.1,.inr e.2.1.2⟩,e.2.1.2,e.2.2⟩⟩

theorem across (same : Viability.PairedSame v u k) (le : k ≤ n) (le' : k ≤ m) :
    Agreement v n u m k := by
  have domain (x : Node) : live v n k x ↔ live u m k x :=
    (liveAt le).trans ((or_congr (writeSame same x) (readSame same x)).trans (liveAt le').symm)
  have rd0 (x : Node) : (atProgram v n k).access x = .read ↔
      (atProgram u m k).access x = .read :=
    (activeRequest le).trans ((readSame same x).trans (activeRequest le').symm)
  have wr0 (x : Node) : (atProgram v n k).access x = .write ↔
      (atProgram u m k).access x = .write :=
    (activeSignal le).trans ((writeSame same x).trans (activeSignal le').symm)
  obtain ⟨steps,cuts,_,_,stores,_⟩ := carry same
  refine ⟨steps,cuts,domain,fun x => eqAccess (rd0 x) (wr0 x),fun _ => rfl,
    fun x => and_congr (domain x) Iff.rfl,?_,?_,
    fun x y => and_congr (domain x) (and_congr (domain y) Iff.rfl),
    fun x y => and_congr (domain x) (and_congr (domain y) Iff.rfl),
    fun x hit => stores x ((activeSignal le).mp hit),
    fun _ hit => sourceSame same ((activeRequest le).mp hit),?_,?_⟩
  · intro x
    have eq := wr0 x
    rw [_root_.W2.Mask.wr,_root_.W2.Mask.wr,wr,wr] at eq
    exact eq
  · intro x
    have eq := rd0 x
    rw [_root_.W2.Mask.rd,_root_.W2.Mask.rd,rd,rd] at eq
    exact eq
  · funext x y
    apply propext
    rw [coPair le,coPair le',writeSame same x,writeSame same y]
  funext x y
  apply propext
  rw [rfPair le,rfPair le']
  refine and_congr (domain x) ⟨fun e => ⟨(readSame same y).mp e.1,
    (sourceSame same e.1).1.symm.trans e.2⟩,?_⟩
  intro e
  have h := (readSame same y).mpr e.1
  exact ⟨h,(sourceSame same h).1.trans e.2⟩

#assert_proof_axioms activeRequest
#assert_proof_axioms activeSignal
#assert_proof_axioms across
#print axioms across
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
