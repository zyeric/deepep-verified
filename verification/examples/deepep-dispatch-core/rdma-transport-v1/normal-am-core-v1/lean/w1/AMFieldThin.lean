import AMFieldCommon

/-! At an original dependency, comparisons from legal clocks cannot
recreate a missing same-tick path. A completed row witnesses the strict
difference on the same event type, without changing any RF or value. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.DeepEP.Normal (XWord)
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program)
open _root_.W2.Stream (Issue Posting Event Ended stage emit)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {i j : Event p}
local notation "base" => _root_.W2.Stream.trace u.bytes cold p
local notation "trial" => raw u.bytes cold p
local notation "chosen" => steps u cold p
local notation "wide" => MaxWindow u cold p
local notation "thin" => twoFields u cold p
local notation "full" => twoOrder u cold p

theorem keptOrTied (key : links u cold p i j) :
    chosen i j ∨ ∀ a, stamp (trial a) i = stamp (trial a) j := by
  rcases key with loc|dep
  · exact .inl (.inl loc)
  cases dep with
  | post x f => exact .inl (.inr (.post x f))
  | _ => exact .inr (fun _ => rfl)

theorem originalPair (C : (Issue v → Nat) → Prop)
    (ok : ∃ T, WorksF u cold p C T) (key : links u cold p i j) :
    Chain (envelopeF u cold p C) i j ↔ Chain chosen i j := by
  constructor
  · intro path
    rcases keptOrTied u cold p key with kept|same
    · exact .edge kept
    obtain ⟨_,sat⟩ := ok
    obtain ⟨fwd,agree⟩ := selectedNeeds u cold p chosen C
      (basisKept u cold p) (inLinks u cold p) sat
    exact tiedPath u cold p chosen C fwd agree path (fun a _ => same a)
  exact fun path => path.enlarge (fun _ _ h => .inl h)

theorem essentialPair (key : Deps.essential u cold p i j) :
    Chain thin i j ↔ chosen i j := by
  rw [← maxFieldsEq u cold p,originalPair u cold p wide ⟨_,maxWorksF u cold p⟩ key.1]
  exact ⟨Deps.essential_direct u cold p key chosen (inFlow u cold p),fun h => .edge h⟩

theorem noStageToDomain (e : Ended v) (w : XWord) :
    ¬ Chain thin (stage p e w) (emit p e .domain) := by
  rw [essentialPair u cold p (Deps.essential_arg u cold p e w .domain)]
  rintro (loc|hit)
  · exact (depActive u cold p (.arg e w .domain)).2.2 loc.1.2.1
  cases hit

theorem equalClosure_iff : Chain thin = Chain full ↔ ¬ Nonempty (Ended v) := by
  constructor
  · rintro eq ⟨e⟩
    have missing := noStageToDomain u cold p e 0
    rw [eq] at missing
    exact missing (.edge (.inl (.inr (.arg e 0 .domain))))
  intro none
  have same : chosen = links u cold p := by
    funext x y
    apply propext
    refine ⟨inLinks u cold p x y,?_⟩
    rintro (loc|dep)
    · exact .inl loc
    cases dep with
    | input i f => exact .inr (.input i f)
    | post x f => exact .inr (.post x f)
    | save e _ => exact (none ⟨e⟩).elim
    | arg e _ _ => exact (none ⟨e⟩).elim
    | operand e _ _ => exact (none ⟨e⟩).elim
  unfold twoFields twoOrder
  rw [same]

/-- The least execution of the thinner program realizes all the
calendars. Every old program execution orders this extra pair. -/
theorem strictOnRow (e : Ended v) (w : XWord) :
    let X := least base thin
    let i := stage p e w
    let j := emit p e .domain
    (∀ a b, Chain thin a b → Chain full a b) ∧
    (∀ Y, Consistent (ordered (program base) full) Y → Y.cause i j) ∧
    Consistent (ordered (program base) thin) X ∧ ¬ X.cause i j ∧
    ¬ Consistent (ordered (program base) full) X ∧
    (∀ tick, wide tick → CalendarAt u cold tick thin X) ∧
    ¬ Works u cold p wide thin := by
  have missing := noStageToDomain u cold p e w
  have valid := witnessFor u cold p chosen wide (basisKept u cold p) (maxWorksF u cold p)
  have old : links u cold p (stage p e w) (emit p e .domain) := .inr (.arg e w .domain)
  refine ⟨fun _ _ path => path.enlarge (fieldsSub u cold p),
    fun _ ok => ok.programOrderCausal (.inl old),valid,missing,?_,
    (maxWorksF u cold p).2.2 _ valid,?_⟩
  · exact fun ok => missing (ok.programOrderCausal (.inl old))
  exact fun works => missing (works.1 _ _ old)

#assert_proof_axioms keptOrTied
#assert_proof_axioms originalPair
#assert_proof_axioms essentialPair
#assert_proof_axioms noStageToDomain
#assert_proof_axioms equalClosure_iff
#assert_proof_axioms strictOnRow
#print axioms equalClosure_iff
#print axioms strictOnRow
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
