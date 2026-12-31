import ODInput
import LWOutput
import ODReaderRows
import ODSampleRow

/-! Receiver rows of one completed cold trace. Enumerate destinations,
then readers and their actually consumed channel slots. No input list
or expert predicate contributes an element to actualRows. -/
namespace Q1.OccurrenceDelivery.Model
open Q1.Progress Q1.Progress.Output Q1.Progress.Output.Dispatch
open Q1.Progress.Output.Dispatch.Late (OutputAt)
open Q1.OccurrenceDelivery.Ledger (domainRows domainRowsComplete domainRowsNodup)
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 7600000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {fit : ∀ d, Q1.Progress.Output.Evening.Fits B d}
    {h : Q1.Progress.Evening.Provider v n} {done : v.Finished n}
    (q : Entrance.Supplied u fit h done)

def actualRows : List Q1.OccurrenceDelivery.Row :=
  (List.finRange 2).flatMap fun d =>
    (domainRows h.cold d n).map (sampleRow q d)

theorem memActual (row : Q1.OccurrenceDelivery.Row) :
    row ∈ actualRows q ↔ ∃ d, ∃ x : Direct.Row v d n, sampleRow q d x = row := by
  rw [actualRows,List.mem_flatMap]
  constructor
  · rintro ⟨d,_,mem⟩
    obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
    exact ⟨d,x,eq⟩
  · rintro ⟨d,x,eq⟩
    exact ⟨d,List.mem_finRange _,List.mem_map.mpr ⟨x,domainRowsComplete h.cold x,eq⟩⟩

theorem keyInj (d : D) (x y : Direct.Row v d n)
    (eq : (sampleRow q d x).key = (sampleRow q d y).key) : x = y := by
  have reader : x.r = y.r := congrArg (fun z : Q1.OccurrenceDelivery.Key => z.1.2) eq
  have token : x.item.key B = y.item.key B := congrArg Prod.snd eq
  cases x with
  | mk r e actual =>
    cases y with
    | mk r' f other =>
      change r = r' at reader
      change e.key B = f.key B at token
      subst r'
      have same := actual.byKey other token
      subst f
      rfl

theorem actualOnce :
    ((actualRows q).map Q1.OccurrenceDelivery.Row.key).Nodup := by
  rw [actualRows,List.map_flatMap]
  simp only [List.map_map]
  unfold List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro d _
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (domainRowsNodup h.cold d n)
    intro x y distinct eq
    exact distinct (keyInj q d x y eq)
  · refine List.Pairwise.imp ?_ (List.nodup_finRange 2)
    intro d d' distinct i hi j hj eq
    obtain ⟨x,_,left⟩ := List.mem_map.mp hi
    obtain ⟨y,_,right⟩ := List.mem_map.mp hj
    have same := left.trans (eq.trans right.symm)
    exact distinct (congrArg (fun z : Q1.OccurrenceDelivery.Key => z.1.1) same)

theorem actualKeys (out : OutputAt q) (d : D) (r : R) (p : Tok) :
    ((d,r),p) ∈ (actualRows q).map Q1.OccurrenceDelivery.Row.key ↔
      wants B d r p.1 p.2 := by
  constructor
  · intro found
    obtain ⟨row,mem,eq⟩ := List.mem_map.mp found
    obtain ⟨i,x,rfl⟩ := (memActual q row).mp mem
    have fixed : (i,x.r) = (d,r) := congrArg Prod.fst eq
    have token : x.item.key B = p := congrArg Prod.snd eq
    have actual := x.actual.eligible
    have di : i = d := congrArg Prod.fst fixed
    have rx : x.r = r := congrArg Prod.snd fixed
    subst d
    subst r
    rw [token] at actual
    exact actual
  · intro hit
    obtain ⟨e,actual,key,_⟩ := (out.key d r p.1 p.2).mp hit
    let x : Direct.Row v d n := ⟨r,e,actual⟩
    refine List.mem_map.mpr ⟨sampleRow q d x,(memActual q _).mpr ⟨d,x,rfl⟩,?_⟩
    exact congrArg (fun p : Tok => ((d,r),p)) key

theorem rowsOK (out : OutputAt q) (route : u.Routed)
    (small : Q1.OccurrenceDelivery.Fits (layout u)) :
    RowsOK (batch u) (layout u) (actualRows q) := by
  refine ⟨actualOnce q,?_,?_⟩
  · rintro ⟨d,r⟩ p
    exact (actualKeys q out d r p).trans (Late.wants_iff route d r p.1 p.2)
  · intro row found k
    obtain ⟨d,x,rfl⟩ := (memActual q row).mp found
    exact sampleFields q d x small k

theorem atSupplied (route : u.Routed) (small : Q1.OccurrenceDelivery.Fits (layout u)) :
    RowsOK (batch u) (layout u) (actualRows q) :=
  rowsOK q (Late.output q) route small

#assert_proof_axioms actualRows
#assert_proof_axioms memActual
#assert_proof_axioms actualOnce
#assert_proof_axioms actualKeys
#assert_proof_axioms rowsOK
#assert_proof_axioms atSupplied
end
end Q1.OccurrenceDelivery.Model
