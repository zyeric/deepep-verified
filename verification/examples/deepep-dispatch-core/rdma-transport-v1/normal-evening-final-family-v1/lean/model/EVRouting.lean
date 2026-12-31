import EVDirectory

/-! Masks determine the permutation. Expert IDs yield this same physical
selection exactly under the routed-input condition. Disagreement yields
a concrete valid key with the wrong presence bit. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event Issue byCut)
open Q1.Progress.Evening (Provider)
open Entrance Channel Join
set_option maxRecDepth 65536
set_option maxHeartbeats 36500000

variable {B : Launch} {v : Pair.Trace B} {m : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v m} {done : v.Finished m} {z : Supplied u fit h done}
    {p : Posting v} {H : Checks p → z.source.g.E} {Y : Execution (Carrier z p) Nat}
    {d : D} {r : R} {s : S} {t i k : Nat}

def Present (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat)
    (d : D) (r : R) (s : S) (t : Nat) :=
  ∃ j, RowEntry z p H Y d r (s,t) j

theorem present_iff (g : Realized z p H Y) (d : D) (r : R) (s : S) (t : Nat) :
    Present z p H Y d r s t ↔ wants B d r s t := by
  constructor
  · rintro ⟨j,x,rank,key,_,ok,_⟩
    exact (g.rows.requested _ _ _ _).mpr ⟨x,rank,key,ok.row⟩
  intro want
  obtain ⟨x,rank,key,_⟩ := (g.rows.requested d r s t).mp want
  have a := rowEntry g x
  rw [rank,key] at a
  exact ⟨number x,a⟩

theorem answer_iff (g : Realized z p H Y)
    (d : D) (r : R) (s : S) (t : Nat) (f : F) (b : Nat) :
    Lookup.answer z.observers d r s t f = some b ↔
      Present z p H Y d r s t ∧ b = outputWord u d r s t f := by
  rw [present_iff g,z.checked.2.1.read,fromInput]

def ExpertRows (z : Supplied u fit h done) (p : Posting v)
    (H : Checks p → z.source.g.E) (Y : Execution (Carrier z p) Nat) :=
  ∀ d r s t, Present z p H Y d r s t ↔ Late.Chosen u d r s t

theorem experts_iff (g : Realized z p H Y) : ExpertRows z p H Y ↔ u.Routed := by
  constructor
  · intro all s t valid d r
    have same := (present_iff g d r s t).symm.trans (all d r s t)
    exact ⟨fun bit => (same.mp ⟨valid,bit⟩).2,fun hit => (same.mpr ⟨valid,hit⟩).2⟩
  exact fun agree d r s t => (present_iff g d r s t).trans (wants_iff agree d r s t)

theorem mismatch (g : Realized z p H Y) (bad : ¬ u.Routed) :
    ∃ d r s t, t < B.length s ∧
    ((Present z p H Y d r s t ∧ ¬ Late.Chosen u d r s t ∧
      ∀ f, Lookup.answer z.observers d r s t f = some (outputWord u d r s t f)) ∨
     (Late.Chosen u d r s t ∧ ¬ Present z p H Y d r s t ∧
      ∀ f, Lookup.answer z.observers d r s t f = none)) := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply (experts_iff g).mp
  intro d r s t
  constructor
  · intro here0
    apply Classical.byContradiction
    intro missing
    have lt := ((present_iff g d r s t).mp here0).1
    exact no ⟨d,r,s,t,lt,.inl ⟨here0,missing,fun f => (answer_iff g _ _ _ _ f _).mpr ⟨here0,rfl⟩⟩⟩
  intro hit
  apply Classical.byContradiction
  intro missing
  refine no ⟨d,r,s,t,hit.1,.inr ⟨hit,missing,?_⟩⟩
  intro f
  exact ((z.byKey d r s t).2 f).mpr (fun bit => missing ((present_iff g d r s t).mpr bit))

variable {w : Pair.Trace B} {n : Nat}
  {h' : Provider w n} {done' : w.Finished n} {z' : Supplied u fit h' done'}
  {p' : Posting w} {H' : Checks p' → z'.source.g.E} {Y' : Execution (Carrier z' p') Nat}

/-- The numeric row and source,token identity survive a change of
scheduler. No identification of the two carriers or clocks is needed. -/
theorem compareRows (g : Realized z p H Y) (g' : Realized z' p' H' Y')
    (d : D) (r : R) (s : S) (t j : Nat) :
    (RowEntry z p H Y d r (s,t) j ↔ RowEntry z' p' H' Y' d r (s,t) j) ∧
    ∀ f, Lookup.answer z.observers d r s t f = Lookup.answer z'.observers d r s t f := by
  refine ⟨(entry_iff g _).trans (entry_iff g' _).symm,?_⟩
  intro f
  by_cases want : wants B d r s t
  · have a := (answer_iff g d r s t f _).mpr ⟨(present_iff g _ _ _ _).mpr want,rfl⟩
    have b := (answer_iff g' d r s t f _).mpr ⟨(present_iff g' _ _ _ _).mpr want,rfl⟩
    exact a.trans b.symm
  exact (((z.byKey d r s t).2 f).mpr want).trans (((z'.byKey d r s t).2 f).mpr want).symm

#assert_proof_axioms present_iff
#assert_proof_axioms answer_iff
#assert_proof_axioms experts_iff
#assert_proof_axioms mismatch
#assert_proof_axioms compareRows
#print axioms compareRows
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve
