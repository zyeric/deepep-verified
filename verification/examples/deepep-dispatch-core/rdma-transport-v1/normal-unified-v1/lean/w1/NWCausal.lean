import NWHistory

/-! Restrict any execution of any mask containing a whole time cut.
The serial program forces strict time order across that cut. The cut is
closed for all actual RF edges and all causes between active accesses. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream
open _root_.W2.Mask (Past Family)
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
  (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskX" => _root_.W2.Mask.execution
local notation "maskP" => _root_.W2.Mask.program

theorem subcut {s : Event p → Prop} {X : Execution (Event p) Nat}
    (ok : Consistent (maskP (program sch) s) X)
    (k : Nat) (has : ∀ i, byCut sch k i → s i) :
    Consistent (prefixAt u.bytes cold p k) (maskX X (byCut sch k)) ∧
    Past (maskX X (fun i => s i ∧ active sch i)) (byCut sch k) := by
  have span := spans u.bytes cold p
  have ref := _root_.W2.Stream.restriction span k
  constructor
  · have eq := (_root_.W2.Mask.nested (program sch) X has).1
    unfold prefixAt
    rw [← eq]
    apply (_root_.W2.Mask.exactRestriction ok).mpr
    intro r live read
    have rd := (_root_.W2.Mask.rd.mp read).2
    have y := span.spans _ rd
    have src : byCut sch k ((sch).fromWrite r) :=
      (_root_.W2.Mask.wr.mp (ref.rfIsWrite (_root_.W2.Mask.rd.mpr ⟨live,rd⟩))).1
    have wr := _root_.W2.Mask.wr (P := program sch) |>.mpr ⟨has _ src,y.writer⟩
    have same : X.readsFrom r = (sch).fromWrite r := by
      apply ok.readsFromUnique read (ok.programOrderCausal ⟨has _ src,has _ live,y.supply⟩)
      intro z write loc
      obtain ⟨inside,actual⟩ := _root_.W2.Mask.wr.mp write
      rcases y.separated z actual loc with hit | before | after
      · exact .inl hit
      · exact .inr (.inl (ok.causalWritesCoherent write wr (loc.trans y.alias.symm)
          (ok.programOrderCausal ⟨inside,has _ src,before⟩)))
      exact .inr (.inr (ok.programOrderCausal ⟨has _ live,inside,after⟩))
    rw [same]
    exact src
  rintro i j ⟨⟨a,b⟩,⟨c,_⟩,edge⟩ ⟨_,early⟩
  refine ⟨b,Nat.lt_of_not_ge fun late => ?_⟩
  have rev := ok.programOrderCausal (a := j) (b := i) ⟨c,a,.inl (Nat.lt_of_lt_of_le early late)⟩
  exact ok.causeIrrefl i (ok.causeTrans edge rev)

theorem activeHistory {X : Execution (Event p) Nat}
    (ok : Consistent (maskP (program sch) (active sch)) X) :
    History u cold p X := by
  have one := fun k => subcut u cold p ok k (fun _ a => a.1)
  have fam := (_root_.W2.Stream.allCuts u.bytes cold p).1
  have closed : ∀ k, Past (maskX X (active sch)) (byCut sch k) := by
    intro k i j edge
    exact (one k).2 i j ⟨⟨edge.1,edge.1⟩,⟨edge.2.1,edge.2.1⟩,edge.2.2⟩
  refine ⟨?_,fun k => (one k).1,fun k n le => _root_.W2.Mask.nested _ X (fam.grows k n le),?_,?_⟩
  · intro k r live rd
    exact (_root_.W2.Mask.wr.mp ((one k).1.rfIsWrite (_root_.W2.Mask.rd.mpr ⟨live,rd⟩))).1
  · intro k Y other i read
    have a := _root_.W2.Stream.forced other read
    have b := _root_.W2.Stream.forced (one k).1 read
    exact ⟨a.source.trans b.source.symm,a.loaded.trans b.loaded.symm,
      (_root_.W2.Mask.wr.mp ((one k).1.rfIsWrite read)).1⟩
  refine ⟨fam.exactAt,fam.grows,closed,?_⟩
  intro k
  have collapse := _root_.W2.Mask.nested (program sch) X (s := byCut sch k)
    (t := active sch) (fun _ a => a.1)
  rw [collapse.1,collapse.2]
  exact (one k).1

#assert_proof_axioms subcut
#assert_proof_axioms activeHistory
end Q1.Progress.Output.Dispatch.Late.Night
