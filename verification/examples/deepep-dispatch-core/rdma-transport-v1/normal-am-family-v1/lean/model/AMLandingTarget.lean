import AMLandingReaders

/-! A landing gap admits the direct overwrite, one target for
each routed copy, and one for every inspection if the field is the
mask. The choices are indexed by the launch, not the tick order.
Each such key determines a unique active target on this trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
open CommVerify.DeepEP.Normal (F)
open EveningC.Reuse (Access ReadsWord)
open EveningC.Reuse.Projection (Op)
open ForwardCredit (Use Need)
open _root_.W2.Open.Landing (Ever)
open _root_.W2.Stream (Event Posting)
set_option maxRecDepth 65536
set_option maxHeartbeats 21000000

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {d c : D} {s : S} {q : Nat} {f : F} {z : Event p}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p
local notation "priorWord" => reservedWord p d c s q f
local notation "nextWord" => reservedWord p d c s (q+4) f

def copyKey (r : R) (hit : Need (CreditBridge.spec (B.slice c) c d s) r q .copy)
    (f : F) : ReaderKey B d c s q f :=
  ⟨(r,.copy),hit,.inl rfl⟩

def inspectKey (B : Launch) (d c : D) (s : S) (q : Nat) (r : R) :
    ReaderKey B d c s q .mask :=
  ⟨(r,.metadata),True.intro,.inr ⟨rfl,rfl⟩⟩

noncomputable def readerTarget (later : Ever v d c s (q+4)) (key : ReaderKey B d c s q f) :
    Event p :=
  requestWord p d c s key.val.1 q key.val.2 (readerClock cold later key).choose f

noncomputable def landingTarget (later : Ever v d c s (q+4)) (f : F) :
    Option (ReaderKey B d c s q f) → Event p
  | none => reservedWord p d c s (q+4) f
  | some key => readerTarget cold p later key

theorem targetInjective (later : Ever v d c s (q+4)) (f : F) :
    Function.Injective (landingTarget cold p later f) := by
  rintro (_|a) (_|b) eq
  · rfl
  · cases eq
  · cases eq
  have name : (d, Op.get c s a.val.1 q a.val.2 (readerClock cold later a).choose f) =
      (d, Op.get c s b.val.1 q b.val.2 (readerClock cold later b).choose f) := Sum.inl.inj eq
  obtain ⟨_,_,r,_,op,_,_⟩ := Op.get.inj (Prod.mk.inj name).2
  exact congrArg some (Subtype.ext (Prod.ext r op))

theorem target_iff (later : Ever v d c s (q+4)) :
    ChoiceAt sch priorWord nextWord z ↔
      ∃ key, landingTarget cold p later f key = z := by
  constructor
  · rintro (rfl|mid)
    · exact ⟨none,rfl⟩
    obtain ⟨r,op,i,act,word,rfl⟩ := (midLanding_iff u cold p later).mp mid
    let key : ReaderKey B d c s q f := ⟨(r,op),readerDemand act word,word⟩
    have tick : (readerClock cold later key).choose = i :=
      Access.unique (readerClock cold later key).choose_spec act
    exact ⟨some key,congrArg (fun j => requestWord p d c s r q op j f) tick⟩
  rintro ⟨key,rfl⟩
  cases key with
  | none => exact .inl rfl
  | some key =>
    exact .inr ((midLanding_iff u cold p later).mpr
      ⟨key.val.1,key.val.2,(readerClock cold later key).choose,
        (readerClock cold later key).choose_spec,key.property.2,rfl⟩)

theorem targetLaw (later : Ever v d c s (q+4)) (f : F)
    (pick : Option (ReaderKey B d c s q f)) :
    ChoiceAt sch (reservedWord p d c s q f) (reservedWord p d c s (q+4) f)
      (landingTarget cold p later f pick) :=
  (target_iff u cold p later).mpr ⟨pick,rfl⟩

theorem exactlyOneTarget (later : Ever v d c s (q+4))
    (gap : FirstGap sch (Used p) priorWord nextWord)
    {T : Event p → Event p → Prop} (small : InclusionMinimal u cold p T) :
    ∃ pick : Option (ReaderKey B d c s q f),
      ∀ other, T priorWord (landingTarget cold p later f other) ↔ other = pick := by
  obtain ⟨sel,valid,rfl⟩ := (minimalData_iff u cold p).mp small
  obtain ⟨pick,eq⟩ := (target_iff u cold p later).mp (valid _ _ gap)
  refine ⟨pick,fun other => ?_⟩
  constructor
  · intro edge
    exact targetInjective cold p later f
      ((onlyChoice u cold p gap (targetLaw u cold p later f other) edge).trans eq.symm)
  rintro rfl
  exact .inr ⟨nextWord,gap,eq.symm⟩

#assert_proof_axioms targetInjective
#assert_proof_axioms target_iff
#assert_proof_axioms targetLaw
#assert_proof_axioms exactlyOneTarget
#print axioms target_iff
#print axioms exactlyOneTarget
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder.Cells
