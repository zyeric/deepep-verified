import MNFrontSpan

/-! A single family of comparison graphs, one per actual cut,
for all words and lanes. The extra causes describe exactly a
downward-closed initial segment of that word's strict versions.
This does not put extra edges in the original combined execution. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
open Q1.Progress.Evening (AtRead)
open Q1.Progress.Evening.Interval (floorAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
variable {a : Input} {u : Run a} {w : Word} {l : L} {i j k : Nat} {f : Nat → Nat}
open CommVerify.EventGraph (Execution Consistent)
open Pulse (Node Writes Reads code number clock)
open Q1.Progress.Evening (Backed)
variable {B : Launch} {v : Pair.Trace B} {c : D} {n : Nat} {X : Execution Node Nat}

theorem span_iff (ok : Backed v n) (lt : i < n) :
    (span v n).cause (.put c w k) (.get c w i l) ↔
      AtRead (v.channel c) i w l ∧ Writes v i (.put c w k) ∧
      w.value ((v.channel c).cut k) ≤ (v.channel c).values i w l := by
  constructor
  · intro edge
    have due : AtRead (v.channel c) i w l := edge.1.2
    have version := (spanShape ok edge).1
    have paid : ReceiptAt v n c w l i k (span v n) :=
      ⟨lt,due,version,spanValid ok,rfl,fun _ before w0 => ⟨w0,version,rfl,before⟩,edge⟩
    have earlier : k < i+1 := spanBound ok edge
    exact ⟨due,⟨Nat.le_of_lt_succ earlier,version.2⟩,paid.lower⟩
  rintro ⟨ask,write,low⟩
  have read : Reads v n (.get c w i l) := ⟨lt,ask⟩
  obtain ⟨j,birth⟩ := (ok c i lt w l ask).birth
  have source : Pulse.source v (.get c w i l) = .put c w j := Pulse.source_iff.mpr birth
  have before : k ≤ j := by
    rw [← birth.value] at low
    exact Nat.le_of_not_gt fun later => Nat.not_lt_of_ge low (write.2 j later)
  refine ⟨read,?_⟩
  rcases Nat.eq_or_lt_of_le before with eq | strict
  · left; rw [source,eq]
  right
  have right := (Pulse.backed ok read).1
  rw [source] at right ⊢
  exact ⟨⟨Nat.le_trans write.1 (Nat.le_of_lt lt),write.2⟩,right,rfl,strict⟩

theorem spanStable {m : Nat} (a0 : Backed v n) (b0 : Backed v m)
    (early : i < n) (late : i < m) :
    (span v n).cause (.put c w k) (.get c w i l) ↔
    (span v m).cause (.put c w k) (.get c w i l) :=
  (span_iff a0 early).trans (span_iff b0 late).symm

def Common (v : Pair.Trace B) :=
  ∃ a0, (∀ n, Consistent (code v n) (span v n)) ∧
    ∀ c w l,
      let g := schedule (v.channel c) w l a0
      Cursor (v.channel c) w l g ∧ Served (v.channel c) w l g ∧
      ∀ i, AtRead (v.channel c) i w l → ∀ n, i < n →
        ReceiptAt v n c w l i (g i) (span v n)

theorem commonOf (cold : v.state 0 = Pair.initial B) (stores : ∀ n, InteriorSources v n)
    (stable : SettledSamples v) : Common v := by
  obtain ⟨a0,pay⟩ := (uniform_iff cold).mp stable
  have all (n) := backedOfInterior cold (stores n)
  refine ⟨a0,fun n => spanValid (all n),?_⟩
  intro c key lane g
  have h : Cursor (v.channel c) key lane g := discipline _ key lane a0
  exact ⟨h,service _ key lane a0,fun _ ask n lt => cursorReceipt (all n) lt h (pay c key lane) ask⟩

theorem Common.localPropagation (yes : Common v) : LocalPropagation v := by
  obtain ⟨a0,_,paid⟩ := yes
  intro c w l
  obtain ⟨order,serve,ack⟩ := paid c w l
  exact ⟨_,order,serve,fun t ask _ _ _ => ⟨_,ack t ask _ (Nat.lt_succ_self _)⟩⟩

theorem common_iff (cold : v.state 0 = Pair.initial B) :
    Common v ↔ SettledSamples v ∧ ∀ n, InteriorSources v n := by
  constructor
  · intro ok
    refine ⟨ok.localPropagation.settled,?_⟩
    obtain ⟨a0,_,paid⟩ := ok
    intro m
    apply (prefixNoJump_iff_interior cold).mp
    apply (prefixNoJump_iff_wordSources cold).mpr
    intro i earlier c w l ask
    have r := (paid c w l).2.2 i ask m earlier
    obtain ⟨j,_,_,_,write,val⟩ := r.source
    exact ⟨j,write,val⟩
  rintro ⟨stable,stores⟩
  exact commonOf cold stores stable

#assert_proof_axioms span_iff
#assert_proof_axioms spanStable
#assert_proof_axioms commonOf
#assert_proof_axioms Common.localPropagation
#assert_proof_axioms common_iff
#print axioms common_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Midnight.Propagation
