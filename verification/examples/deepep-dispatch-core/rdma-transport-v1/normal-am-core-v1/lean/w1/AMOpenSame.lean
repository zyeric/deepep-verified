import AMOpenStitch

/-! Two independently chosen slices have exactly the same coherence
and read sources on matched active events. For the stitched extension
all causes are reflected as well. Comparisons use live endpoints and
typed reads only. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.EventGraph (Execution)
open _root_.W2.Stream (Event Posting Fact label uniqueLabel recorded prefixAt byCut)
open EveningC.SerialCut (program prior)
open _root_.W2.Mask (wr rd)
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i i' : Event p} {j j' : Event q}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {S : Event q → Event q → Prop} {Y : Execution (Event q) Nat}
    {same : Viability.PairedSame v w n}
local notation "schA" => _root_.W2.Stream.trace u.bytes cold p
local notation "schB" => _root_.W2.Stream.trace u.bytes init q
local notation "maskX" => _root_.W2.Mask.execution

theorem Match.kind (a : Match u cold init n i j) (k : Nat) :
    (prefixAt u.bytes cold p k).access i = (prefixAt u.bytes init q k).access j := by
  simp only [prefixAt,_root_.W2.Mask.program,program,a.access]
  by_cases h : byCut schA k i
  · rw [ite_eq_left h,ite_eq_left ((a.stamp k).mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt (a.stamp k).mpr h)]

theorem Match.co (a : Match u cold init n i j) (b : Match u cold init n i' j')
    (s : Slice u cold n R X) (t : Slice u init n S Y)
    (given : X.coherence i i') : Y.coherence j j' := by
  obtain ⟨wi,wi',eq⟩ := s.valid.coherenceTyped given
  have left : (schA).access i = .write := (wr.mp wi).2
  have right : (schA).access i' = .write := (wr.mp wi').2
  have ne : i ≠ i' := by
    rintro rfl
    exact s.valid.coherenceIrrefl _ given
  have before : prior schA i i' := by
    rcases (_root_.W2.Stream.spans u.bytes cold p).ordered i i' left right eq ne with yes|bad
    · exact yes
    have rev := s.cover i' i ⟨⟨b.left,a.left,bad⟩,eq.symm,.inl ⟨wi',.inr wi⟩⟩
    have wrong := s.valid.causalWritesCoherent wi' wi eq.symm rev
    exact (s.valid.coherenceIrrefl i (s.valid.coherenceTrans given wrong)).elim
  have l : (prefixAt u.bytes init q n).access j = .write :=
    (a.kind n).symm.trans wi
  have r : (prefixAt u.bytes init q n).access j' = .write :=
    (b.kind n).symm.trans wi'
  have loc := (a.alias b).mp eq
  exact t.valid.causalWritesCoherent l r loc
    (t.cover j j' ⟨⟨a.right,b.right,(a.earlier b).mp before⟩,loc,.inl ⟨l,.inr r⟩⟩)

theorem Match.read (a : Match u cold init n i j)
    (s : Slice u cold n R X) (t : Slice u init n S Y) (paid : Includes same p q)
    (typed : (prefixAt u.bytes cold p n).access i = .read) :
    Match u cold init n (X.readsFrom i) (Y.readsFrom j) ∧ X.readValue i = Y.readValue j := by
  have other : (prefixAt u.bytes init q n).access j = .read := (a.kind n).symm.trans typed
  have first := cutReads u cold s.valid s.cover i typed
  have last := cutReads u init t.valid t.cover j other
  have names : label p (X.readsFrom i) = label q (Y.readsFrom j) := by
    rw [first.source,last.source]
    exact congrArg Fact.source a.data
  have before : byCut schA n (X.readsFrom i) := (wr.mp (s.valid.rfIsWrite typed)).1
  obtain ⟨y,atY⟩ := matchForward (u := u) paid init before
  have eq := uniqueLabel q y (Y.readsFrom j) (atY.name.symm.trans names)
  subst y
  exact ⟨atY,(s.valid.valueAgreement typed).trans
    (atY.payload.trans (t.valid.valueAgreement other).symm)⟩

/-- Pairwise observations include causes between different addresses.
There is no equality claim about the input program orders R and flow.
The same matched endpoints are compared at every cut. -/
structure SamePrefix (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (X : Execution (Event p) Nat)
    (Y : Execution (Event q) Nat) : Prop where
  records : ∀ k, k ≤ n → _root_.W2.Stream.recorded u.bytes cold p k = _root_.W2.Stream.recorded u.bytes init q k
  forward : ∀ i, byCut (_root_.W2.Stream.trace u.bytes cold p) n i →
    ∃ j : Event q, Match u cold init n i j
  backward : ∀ j, byCut (_root_.W2.Stream.trace u.bytes init q) n j →
    ∃ i : Event p, Match u cold init n i j
  reads : ∀ i j, Match u cold init n i j →
    (prefixAt u.bytes cold p n).access i = .read →
      Match u cold init n (X.readsFrom i) (Y.readsFrom j) ∧ X.readValue i = Y.readValue j
  relations : ∀ i j i' j', Match u cold init n i j → Match u cold init n i' j' →
    (Depends p i i' ↔ Depends q j j') ∧ (X.cause i i' ↔ Y.cause j j') ∧
    (X.coherence i i' ↔ Y.coherence j j') ∧
    ∀ k,
      let A := maskX X (byCut (_root_.W2.Stream.trace u.bytes cold p) k)
      let C := maskX Y (byCut (_root_.W2.Stream.trace u.bytes init q) k)
      (A.cause i i' ↔ C.cause j j') ∧ (A.coherence i i' ↔ C.coherence j j')

theorem samePrefix (s : Slice u cold n R X) (kept : Keeps same p q)
    (init : w.state 0 = Pair.initial B) :
    SamePrefix u cold init n X (stitch u cold init n q X) := by
  let Y := stitch u cold init n q X
  have t := restrict (generatedFlow u init q) (stitchValid s kept init) n
  refine ⟨fun _ le => records u cold init kept le,fun _ live =>
    matchForward (u := u) kept.1 init live,?_,?_,?_⟩
  · intro j atJ
    obtain ⟨i,b⟩ := matchForward (u := u) kept.2 cold atJ
    exact ⟨i,b.swap⟩
  · intro i j a rd0
    have rr := a.read s t kept.1 rd0
    exact rr
  intro i j x y a b
  have cause : X.cause i x ↔ Y.cause j y := a.cause b X
  have co : X.coherence i x ↔ Y.coherence j y :=
    ⟨fun edge => (a.co b s t edge).2.2,
      fun edge => a.swap.co b.swap t s ⟨a.right,b.right,edge⟩⟩
  refine ⟨⟨a.dependency b kept.1,a.swap.dependency b.swap kept.2⟩,cause,co,?_⟩
  intro k
  exact ⟨and_congr (a.stamp k) (and_congr (b.stamp k) cause),
    and_congr (a.stamp k) (and_congr (b.stamp k) co)⟩

#assert_proof_axioms Match.kind
#assert_proof_axioms Match.co
#assert_proof_axioms Match.read
#assert_proof_axioms samePrefix
#print axioms samePrefix
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
