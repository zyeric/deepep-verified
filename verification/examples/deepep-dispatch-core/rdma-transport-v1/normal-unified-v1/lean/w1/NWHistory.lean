import LWPrefixData

/-! One unbounded event space. A competing execution can add edges, but not
reverse a strict time comparison between two active operations. -/
namespace Q1.Progress.Output.Dispatch.Late.Night
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream
open _root_.W2.Mask (Backed Past Family)
open EveningC.SerialCut (program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
  (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "maskX" => _root_.W2.Mask.execution
local notation "maskP" => _root_.W2.Mask.program

structure History (X : Execution (Event p) Nat) : Prop where
  backed : ∀ k, Backed (program sch) X (byCut sch k)
  valid : ∀ k, Consistent (prefixAt u.bytes cold p k) (maskX X (byCut sch k))
  nested : ∀ k n, k ≤ n →
    maskP (prefixAt u.bytes cold p n) (byCut sch k) = prefixAt u.bytes cold p k ∧
    maskX (maskX X (byCut sch n)) (byCut sch k) = maskX X (byCut sch k)
  agrees : ∀ k, ∀ Y : Execution (Event p) Nat, Consistent (prefixAt u.bytes cold p k) Y →
    ∀ i, (prefixAt u.bytes cold p k).access i = .read →
      Y.readsFrom i = X.readsFrom i ∧ Y.readValue i = X.readValue i ∧
      byCut sch k (X.readsFrom i)
  causal : Family (maskP (program sch) (active sch)) (maskX X (active sch))
      (date sch) (byCut sch)

theorem historyOf {X : Execution (Event p) Nat} (ok : Consistent (program sch) X) :
    History u cold p X := by
  have span := spans u.bytes cold p
  have backed (k) : Backed (program sch) X (byCut sch k) := by
    intro r live rd
    rw [(span.fixed ok rd).1]
    exact (_root_.W2.Mask.exactRestriction span.consistent).mp
      (_root_.W2.Stream.restriction span k) _ live rd
  have valid := fun k => (_root_.W2.Mask.exactRestriction ok).mpr (backed k)
  have family := (_root_.W2.Stream.allCuts u.bytes cold p).1
  refine ⟨backed,valid,fun k n le => _root_.W2.Mask.nested _ X (family.grows k n le),?_,?_⟩
  · intro k Y good i read
    obtain ⟨live,rd⟩ := _root_.W2.Mask.rd.mp read
    have ref := span.fixed ok rd
    have localRead := _root_.W2.Stream.forced good read
    exact ⟨localRead.source.trans ref.1.symm,localRead.loaded.trans ref.2.symm,backed k i live rd⟩
  refine ⟨family.exactAt,family.grows,?_,?_⟩
  · rintro k i j ⟨a,_,edge⟩ ⟨_,early⟩
    refine ⟨a,Nat.lt_of_not_ge fun late => ?_⟩
    have rev := ok.programOrderCausal (a := j) (b := i) (.inl (Nat.lt_of_lt_of_le early late))
    exact ok.causeIrrefl i (ok.causeTrans edge rev)
  intro k
  have collapse := _root_.W2.Mask.nested (program sch) X (s := byCut sch k)
    (t := active sch) (fun _ a => a.1)
  rw [collapse.1,collapse.2]
  exact valid k

theorem witness :
    Consistent (program sch) (execution sch) ∧ History u cold p (execution sch) ∧
    Family (maskP (program sch) (active sch)) (maskX (execution sch) (active sch))
      (date sch) (byCut sch) :=
  ⟨(spans u.bytes cold p).consistent,historyOf u cold p (spans u.bytes cold p).consistent,
    (_root_.W2.Stream.allCuts u.bytes cold p).1⟩

#assert_proof_axioms historyOf
#assert_proof_axioms witness
end Q1.Progress.Output.Dispatch.Late.Night
