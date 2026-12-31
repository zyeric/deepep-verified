import AMGapSites

/-! Only the first two copies of each owner and the first reuse
of each landing slot matter. These are conditions on the control
trace alone. The consumption witness can be later than the reuse. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Event Posting Issue fill actualCopy)
set_option maxRecDepth 65536
set_option maxHeartbeats 23000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "gap" => FirstGap sch (Used p)

def BufferClear (v : Pair.Trace B) :=
  ∀ (c d : D) (r : R) (n : Nat), 1 < issued (v.channel c) d r n →
    ∃ k, 0 < taken (v.channel c) d r k

def BufferCovered (v : Pair.Trace B) :=
  ∀ i j : Issue v, i.owner = j.owner → i.j = 0 → j.j = 1 → Deps.Served i

def ControlClear (v : Pair.Trace B) := BufferClear v ∧ LandingClear v

include cold in
theorem bufferClear_iff : BufferClear v ↔ BufferCovered v := by
  constructor
  · intro clear0 i j same zero one
    have next : j.j < issued (v.channel j.item.point.channel) j.d j.r (j.start+1) :=
      j.action.output.2
    rw [one] at next
    obtain ⟨k,seen⟩ := clear0 _ _ _ _ next
    have valid : Consumed v i.d i.r k i.item.point := by
      change i.j < taken (v.channel i.item.point.channel) i.d i.r k
      simp only [Issue.owner,Prod.mk.injEq] at same
      rw [zero,same.1,same.2.1,same.2.2]
      exact seen
    obtain ⟨e,eq,_⟩ := (i.atEnd cold k).mp valid
    exact ⟨e,eq⟩
  intro paid c d r n seen
  obtain ⟨_,_,_,_,cp⟩ := copyOfIssued (u := v.channel c) (congrFun cold c) seen
  obtain ⟨j,own,one,_⟩ := actualCopy (v := v) cp
  obtain ⟨i,same,zero⟩ := previousIssue cold j (by omega : 0 < j.j)
  obtain ⟨e,eq⟩ := paid i j same zero one
  have name := same.trans own
  have done : i.j < taken (v.channel i.item.point.channel) i.d i.r (e.last+1) :=
    (i.atEnd cold _).mpr ⟨e,eq,Nat.lt_succ_self _⟩
  simp only [Issue.owner,Prod.mk.injEq] at name
  rw [zero,name.1,name.2.1,name.2.2] at done
  exact ⟨_,done⟩

theorem noGap_iff : (∀ x y, ¬ gap x y) ↔ ControlClear v := by
  constructor
  · intro none
    constructor
    · apply (bufferClear_iff cold).mpr
      intro i j same zero one
      apply Classical.byContradiction
      intro no
      exact none _ _ ((gapAt_iff u cold p).mpr (.buffer i j .domain same zero one no))
    intro d c s q small later
    apply Classical.byContradiction
    intro no
    exact none _ _ ((gapAt_iff u cold p).mpr (.landing d c s q .domain small later no))
  intro clear0 x y h
  cases (gapAt_iff u cold p).mp h with
  | landing d c s q f small later no => exact no (clear0.2 d c s q small later)
  | buffer i j f same zero one no =>
    exact no ((bufferClear_iff cold).mp clear0.1 i j same zero one)

theorem gaps_iff : (∃ x y, gap x y) ↔ ¬ ControlClear v := by
  constructor
  · rintro ⟨x,y,h⟩ clear0
    exact (noGap_iff u cold p).mpr clear0 x y h
  intro bad
  apply Classical.byContradiction
  intro no
  exact bad ((noGap_iff u cold p).mp (fun x y h => no ⟨x,y,h⟩))

/-- Testing any single, fixed field suffices for existence of a gap.
The different fields still need separate repairs. -/
theorem oneField_iff (f : F) :
    ControlClear v ↔
      (∀ i j, ¬ gap (fill p i f) (fill p j f)) ∧
      ∀ d c s q, ¬ gap (reservedWord p d c s q f) (reservedWord p d c s (q+4) f) := by
  constructor
  · intro clear0
    have none := (noGap_iff u cold p).mpr clear0
    exact ⟨fun _ _ => none _ _,fun _ _ _ _ => none _ _⟩
  rintro ⟨buf,land⟩
  apply (noGap_iff u cold p).mp
  intro x y h
  cases (gapAt_iff u cold p).mp h with
  | landing d c s q g small later no =>
    exact land d c s q ((gapAt_iff u cold p).mpr (.landing d c s q f small later no))
  | buffer i j g same zero one no =>
    exact buf i j ((gapAt_iff u cold p).mpr (.buffer i j f same zero one no))

#assert_proof_axioms bufferClear_iff
#assert_proof_axioms noGap_iff
#assert_proof_axioms gaps_iff
#assert_proof_axioms oneField_iff
#print axioms noGap_iff
#print axioms oneField_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
