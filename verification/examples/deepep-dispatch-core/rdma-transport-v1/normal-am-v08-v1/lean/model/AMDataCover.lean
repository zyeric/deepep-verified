import AMAdjacentWriters
import AMDataEdge

/-! An exact local test for the data observation. A first write may
have readers but no selected reader. At its next overwrite the order
then has to keep either the direct writer pair or a supply to one of
those readers. The reader-to-overwrite edge is already mandatory. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open EveningC.SerialCut (program)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {i j : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "keys" => DataEdge u cold p
local notation "gap" => FirstGap sch (Used p)
local notation "old" => flow u cold p

theorem forcedRepair (sub : ∀ x y, R x y → old x y)
    (pair : NextWriter sch i j) (path : Chain R i j) : Repair sch R i j := by
  have single := Deps.localChain u cold p sub path (congrArg Reuse.level pair.same)
  rcases pair.repair (R := fun x y => R x y ∧ localOrder (program sch) x y)
      (fun _ _ e => e.2) single with edge|⟨r,m,d⟩
  · exact .inl edge.1
  exact .inr ⟨r,m,d.1⟩

theorem gapUnfilled (g : gap i j) : ¬ Repair sch keys i j := by
  have none (z : Event p) (dep : ServedEdge p i z) : False :=
    notWriter (usedRead u cold p (servedType u cold p dep).1) g.pair.first rfl
  have span := _root_.W2.Stream.spans u.bytes cold p
  rintro (d|⟨r,m,d⟩)
  · rcases d with dep|⟨key,_⟩
    · exact none _ dep
    obtain ⟨r,mid⟩ := g.someRead
    exact key.2 ⟨r,(g.pair.incoming mid).1,(g.pair.outgoing mid).1⟩
  rcases d with dep|⟨_,wr|⟨_,used|older⟩⟩
  · exact none _ dep
  · exact notWriter m.read wr rfl
  · exact g.unused r m used
  exact g.initial ((g.pair.older span m).mp older)

theorem fillNext (keep : ∀ x y, keys x y → R x y)
    (patch : ∀ x y, gap x y → Repair sch R x y)
    (pair : NextWriter sch i j) : Chain R i j := by
  have via (r) (m : MidRead sch i j r) (entry : R i r) : Chain R i j :=
    .join (.edge entry) (.edge (keep r j (.inr ⟨pair.outgoing m,.inl pair.last⟩)))
  have known (r) (m : MidRead sch i j r) (hit : Used p r ∨ ∃ w, Older sch r w) :
      Chain R i j :=
    via r m (keep i r (.inr ⟨pair.incoming m,.inr ⟨m.read,hit⟩⟩))
  by_cases read : ∃ r, MidRead sch i j r
  · obtain ⟨r,m⟩ := read
    by_cases older : HasEarlier sch i
    · exact known r m (.inr ((pair.older (_root_.W2.Stream.spans u.bytes cold p) m).mpr older))
    by_cases selected : ∃ z, MidRead sch i j z ∧ Used p z
    · obtain ⟨z,mid,hit⟩ := selected
      exact known z mid (.inl hit)
    have missing : gap i j :=
      ⟨pair,older,⟨r,m⟩,fun z mid hit => selected ⟨z,mid,hit⟩⟩
    rcases patch i j missing with direct|⟨z,mid,edge⟩
    · exact .edge direct
    exact via z mid edge
  exact .edge (keep i j (.inr ⟨pair.bare read,.inl pair.last⟩))

theorem cover_iff (sub : ∀ i j, R i j → old i j) :
    DataResults u cold p R ↔
      (∀ i j, keys i j → R i j) ∧ ∀ i j, gap i j → Repair sch R i j := by
  rw [data_iff u cold p sub,nextWriter_iff (trace_ranked u.bytes cold p)]
  constructor
  · exact fun h => ⟨h.2,fun x y g => forcedRepair u cold p sub g.pair (h.1 x y g.pair)⟩
  exact fun h => ⟨fun _ _ pair => fillNext u cold p h.1 h.2 pair,h.1⟩

theorem intersection_iff :
    DataResults u cold p keys ↔ ∀ i j, ¬ gap i j := by
  rw [cover_iff u cold p (dataSub u cold p)]
  exact ⟨fun h i j g => gapUnfilled u cold p g (h.2 i j g),
    fun clear0 => ⟨fun _ _ h => h,fun i j g => (clear0 i j g).elim⟩⟩

theorem leastGap_iff :
    (∃ R : Event p → Event p → Prop,
      (∀ i j, R i j → old i j) ∧ DataResults u cold p R ∧
      ∀ T : Event p → Event p → Prop, (∀ i j, T i j → old i j) →
        DataResults u cold p T → ∀ i j, R i j → T i j) ↔
    ∀ i j, ¬ gap i j := by
  rw [leastData_iff u cold p,← intersection_iff u cold p,data_iff u cold p (dataSub u cold p)]
  exact ⟨fun h => ⟨h,fun _ _ d => d⟩,And.left⟩

#assert_proof_axioms forcedRepair
#assert_proof_axioms gapUnfilled
#assert_proof_axioms fillNext
#assert_proof_axioms cover_iff
#assert_proof_axioms intersection_iff
#assert_proof_axioms leastGap_iff
#print axioms cover_iff
#print axioms leastGap_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
