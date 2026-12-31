import W2Mask

/-! Compose a fixed data execution with a control execution on a disjoint
address space. On the control side the only original causes are actual
writer-to-request edges. Publication enters a write, observation leaves a
read. Each such trip back to data has to be justified in the original data
execution. Trips in the opposite direction may add control causes.

The cut family witnesses strict RF and coherence order on control events.
It does not order all events by time. In particular, a read may sample an
older control version even when a newer one has already occurred. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
open CommVerify.EventGraph (Program Execution Consistent Communication)
open _root_.W2.Mask (Past Backed exactRestriction)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {A B D E : Type}
    {P : Program A D Nat} {X : Execution A Nat}
    {Q : Program B E Nat} {Z : Execution B Nat}
    {L : A → B → Prop} {R : B → A → Prop}
    {U : Nat → A → Prop} {V : Nat → B → Prop}

/-- Four blocks, with no closure implicit in this definition. -/
def blocks (p : A → A → Prop) (q : B → B → Prop)
    (L : A → B → Prop) (R : B → A → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => p a b
  | .inl a, .inr b => L a b
  | .inr a, .inl b => R a b
  | .inr a, .inr b => q a b

def separate (p : A → A → Prop) (q : B → B → Prop) :=
  blocks p q (fun _ _ => False) (fun _ _ => False)

def program (P : Program A D Nat) (Q : Program B E Nat)
    (L : A → B → Prop) (R : B → A → Prop) : Program (A ⊕ B) (D ⊕ E) Nat where
  access := Sum.elim P.access Q.access
  address := Sum.elim (fun a => .inl (P.address a)) (fun b => .inr (Q.address b))
  writeValue := Sum.elim P.writeValue Q.writeValue
  programOrder := blocks P.programOrder Q.programOrder L R
  release := Sum.elim P.release Q.release
  acquire := Sum.elim P.acquire Q.acquire
  scopeCompatible := separate P.scopeCompatible Q.scopeCompatible
  initializes := Sum.elim P.initializes Q.initializes

/-- Nonempty paths through old causes and precisely the proposed cross edges. -/
inductive Path (X : Execution A Nat) (Z : Execution B Nat)
    (L : A → B → Prop) (R : B → A → Prop) (a : A ⊕ B) : A ⊕ B → Prop where
  | one {b} : blocks X.cause Z.cause L R a b → Path X Z L R a b
  | next {b c} : Path X Z L R a b → blocks X.cause Z.cause L R b c → Path X Z L R a c

def execution (X : Execution A Nat) (Z : Execution B Nat)
    (L : A → B → Prop) (R : B → A → Prop) : Execution (A ⊕ B) Nat where
  readsFrom := Sum.elim (fun a => .inl (X.readsFrom a)) (fun b => .inr (Z.readsFrom b))
  readValue := Sum.elim X.readValue Z.readValue
  coherence := separate X.coherence Z.coherence
  cause := Path X Z L R

def live (U : Nat → A → Prop) (V : Nat → B → Prop) (k : Nat) : A ⊕ B → Prop :=
  Sum.elim (U k) (V k)

structure Laws (P : Program A D Nat) (X : Execution A Nat)
    (Q : Program B E Nat) (Z : Execution B Nat)
    (L : A → B → Prop) (R : B → A → Prop)
    (U : Nat → A → Prop) (V : Nat → B → Prop) : Prop where
  left : Consistent P X
  right : Consistent Q Z
  ctrl : ∀ a b, Z.cause a b ↔ Q.access b = .read ∧ Z.readsFrom b = a
  pastLeft : ∀ k, Past X (U k)
  backLeft : ∀ k, Backed P X (U k)
  backRight : ∀ k, Backed Q Z (V k)
  rfEarly : ∀ r, Q.access r = .read → ∃ k, V k (Z.readsFrom r) ∧ ¬ V k r
  coEarly : ∀ a b, Z.coherence a b → ∃ k, V k a ∧ ¬ V k b
  publish : ∀ a w, L a w → Q.access w = .write ∧ ∀ k, V k w → U k a
  observe : ∀ r b, R r b → Q.access r = .read ∧ ∀ k, U k b → V k r
  returns : ∀ a w r b, L a w → Z.readsFrom r = w → R r b → X.cause a b

theorem Path.chain {a b c : A ⊕ B} (first : Path X Z L R a b)
    (second : Path X Z L R b c) : Path X Z L R a c := by
  induction second with
  | one edge => exact .next first edge
  | next _ edge ih => exact .next ih edge

/-- No paths were added solely to ensure a desired final ordering. -/
theorem Path.least {a b : A ⊕ B} (path : Path X Z L R a b)
    (S : A ⊕ B → A ⊕ B → Prop)
    (base : ∀ i j, blocks X.cause Z.cause L R i j → S i j)
    (trans : ∀ i j k, S i j → S j k → S i k) : S a b := by
  induction path with
  | one edge => exact base _ _ edge
  | next _ edge ih => exact trans _ _ _ ih (base _ _ edge)

local notation "G" => program P Q L R
local notation "Y" => execution X Z L R
local notation "atCut" => live U V

namespace Laws
variable (h : Laws P X Q Z L R U V)
include h

private theorem edgePast (k : Nat) (a b : A ⊕ B)
    (e : blocks X.cause Z.cause L R a b) : atCut k b → atCut k a := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact h.pastLeft k a b e
    | inr b => exact (h.publish a b e).2 k
  | inr a =>
    cases b with
    | inl b => exact (h.observe a b e).2 k
    | inr b =>
      obtain ⟨rd,eq⟩ := (h.ctrl a b).mp e
      subst a
      exact fun seen => h.backRight k b seen rd

theorem past (k : Nat) : Past Y (atCut k) := by
  intro a b path
  exact Path.least path (fun i j => atCut k j → atCut k i)
    (h.edgePast k) (fun _ _ _ ab bc seen => ab (bc seen))

theorem backed (k : Nat) : Backed G Y (atCut k) := by
  rintro (a|b)
  · exact h.backLeft k a
  · exact h.backRight k b

/-- A data-rooted path is either an old data cause or has a final
publication preceded and followed by zero or one old cause on each side. -/
private def Reach (X : Execution A Nat) (Z : Execution B Nat)
    (L : A → B → Prop) (a : A) : A ⊕ B → Prop
  | .inl b => X.cause a b
  | .inr r => ∃ x w, (a = x ∨ X.cause a x) ∧ L x w ∧ (w = r ∨ Z.cause w r)

private theorem compress {a : A} {b : A ⊕ B}
    (path : Path X Z L R (.inl a) b) : Reach X Z L a b := by
  induction path with
  | @one b edge =>
    cases b with
    | inl b => exact edge
    | inr r => exact ⟨a,r,.inl rfl,edge,.inl rfl⟩
  | @next b c _ edge ih =>
    cases b with
    | inl b =>
      cases c with
      | inl c => exact h.left.causeTrans (a := a) (b := b) (c := c) ih edge
      | inr r => exact ⟨b,r,.inr ih,edge,.inl rfl⟩
    | inr r =>
      obtain ⟨x,w,before,pub,tail⟩ := ih
      cases c with
      | inl c =>
        have rf : Z.readsFrom r = w := by
          rcases tail with eq|ctrl
          · subst w
            have impossible := (h.publish x r pub).1.symm.trans (h.observe r c edge).1
            contradiction
          exact ((h.ctrl w r).mp ctrl).2
        have back := h.returns x w r c pub rf edge
        rcases before with eq|earlier
        · subst x
          exact back
        exact h.left.causeTrans earlier back
      | inr t =>
        refine ⟨x,w,before,pub,.inr ?_⟩
        rcases tail with eq|ctrl
        · subst w
          exact edge
        exact h.right.causeTrans (c := t) ctrl edge

theorem leftCause (a b : A) : (Y).cause (.inl a) (.inl b) ↔ X.cause a b :=
  ⟨fun path => h.compress path,fun edge => .one edge⟩

/-- A path out of any non-read on the right must start by following RF.
At a cut separating that first pair the final endpoint is still absent. -/
private theorem first {w : B} {b : A ⊕ B} (nr : Q.access w ≠ .read)
    (path : Path X Z L R (.inr w) b) : ∃ k, V k w ∧ ¬ atCut k b := by
  induction path with
  | @one b edge =>
    cases b with
    | inl b => exact (nr (h.observe w b edge).1).elim
    | inr r =>
      obtain ⟨rd,eq⟩ := (h.ctrl w r).mp edge
      subst w
      exact h.rfEarly r rd
  | @next b c _ edge ih =>
    obtain ⟨k,yes,no⟩ := ih
    exact ⟨k,yes,fun seen => no (h.edgePast k b c edge seen)⟩

/-- The last step into a request uses its exact source. This does not
require the source to be the newest write at the request cut. -/
private theorem last {a : A ⊕ B} {r : B} (rd : Q.access r = .read)
    (path : Path X Z L R a (.inr r)) :
    a = .inr (Z.readsFrom r) ∨ Path X Z L R a (.inr (Z.readsFrom r)) := by
  cases path with
  | one edge =>
    cases a with
    | inl a =>
      have impossible := (h.publish a r edge).1.symm.trans rd
      contradiction
    | inr w => exact .inl (congrArg Sum.inr ((h.ctrl w r).mp edge).2.symm)
  | @next b _ prior edge =>
    cases b with
    | inl b =>
      have impossible := (h.publish b r edge).1.symm.trans rd
      contradiction
    | inr w =>
      have eq := ((h.ctrl w r).mp edge).2
      subst w
      exact .inr prior

private theorem irrefl (a : A ⊕ B) : ¬ (Y).cause a a := by
  intro path
  cases a with
  | inl a => exact h.left.causeIrrefl a ((h.leftCause a a).mp path)
  | inr r =>
    by_cases rd : Q.access r = .read
    · obtain ⟨k,yes,no⟩ := h.rfEarly r rd
      rcases h.last rd path with eq|prior
      · exact no ((Sum.inr.inj eq).symm ▸ yes)
      exact no (h.past k _ _ prior yes)
    obtain ⟨_,yes,no⟩ := h.first rd path
    exact no yes

private theorem controlWrites {a b : B} (wa : Q.access a = .write)
    (wb : Q.access b = .write) (loc : Q.address a = Q.address b)
    (path : (Y).cause (.inr a) (.inr b)) : Z.coherence a b := by
  have ne : a ≠ b := by
    intro eq
    subst b
    exact h.irrefl _ path
  rcases h.right.coherenceTotal wa wb loc ne with co|rev
  · exact co
  obtain ⟨k,yes,no⟩ := h.coEarly b a rev
  exact (no (h.past k _ _ path yes)).elim

private theorem noCycle {a b : A ⊕ B} (path : (Y).cause a b) :
    ¬ Communication G Y b a := by
  intro comm
  cases comm with
  | readsFrom rd =>
    cases a with
    | inl a =>
      exact h.left.noCommunicationCycle
        ((h.leftCause a (X.readsFrom a)).mp path) (.readsFrom rd)
    | inr r =>
      obtain ⟨k,yes,no⟩ := h.rfEarly r rd
      exact no (h.past k _ _ path yes)
  | fromRead rd co =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact h.left.noCommunicationCycle
          ((h.leftCause a b).mp path) (.fromRead rd co)
      | inr r => cases co
    | inr w =>
      cases b with
      | inl b => cases co
      | inr r =>
        obtain ⟨k,yes,no⟩ := h.coEarly (Z.readsFrom r) w co
        rcases h.last (r := r) rd path with eq|prior
        · exact no ((Sum.inr.inj eq).symm ▸ yes)
        exact no (h.past k _ _ prior yes)

theorem valid : Consistent G Y := by
  constructor
  · rintro (a|b) rd
    · exact h.left.rfIsWrite (r := a) rd
    exact h.right.rfIsWrite (r := b) rd
  · rintro (a|b) rd
    · exact congrArg Sum.inl (h.left.rfSameAddress (r := a) rd)
    exact congrArg Sum.inr (h.right.rfSameAddress (r := b) rd)
  · rintro (a|b) rd
    · exact h.left.valueAgreement (r := a) rd
    exact h.right.valueAgreement (r := b) rd
  · rintro (a|b) (c|d) po
    · exact .one (h.left.programOrderCausal (a := a) (b := c) po)
    · exact .one po
    · exact .one po
    exact .one (h.right.programOrderCausal (a := b) (b := d) po)
  · rintro (a|b) rd rel acq sc
    · exact .one (h.left.directSyncCausal (r := a) rd rel acq sc)
    exact .one (h.right.directSyncCausal (r := b) rd rel acq sc)
  · exact fun p q => Path.chain p q
  · exact h.irrefl
  · rintro (a|b) (c|d) co
    · obtain ⟨w,u,loc⟩ := h.left.coherenceTyped (a := a) (b := c) co
      exact ⟨w,u,congrArg Sum.inl loc⟩
    · cases co
    · cases co
    obtain ⟨w,u,loc⟩ := h.right.coherenceTyped (a := b) (b := d) co
    exact ⟨w,u,congrArg Sum.inr loc⟩
  · rintro (a|b) (c|d) (e|f) u v
    · exact h.left.coherenceTrans (a := a) (b := c) (c := e) u v
    · cases v
    · cases u
    · cases u
    · cases u
    · cases u
    · cases v
    exact h.right.coherenceTrans (a := b) (b := d) (c := f) u v
  · rintro (a|b)
    · exact h.left.coherenceIrrefl a
    exact h.right.coherenceIrrefl b
  · rintro (a|b) (c|d) wa wb loc ne
    · exact h.left.coherenceTotal (a := a) (b := c) wa wb (Sum.inl.inj loc)
        (fun e => ne (congrArg Sum.inl e))
    · cases loc
    · cases loc
    exact h.right.coherenceTotal (a := b) (b := d) wa wb (Sum.inr.inj loc)
      (fun e => ne (congrArg Sum.inr e))
  · rintro (a|b) (c|d) wa wb loc path
    · exact h.left.causalWritesCoherent wa wb (Sum.inl.inj loc) ((h.leftCause a c).mp path)
    · cases loc
    · cases loc
    exact h.controlWrites (a := b) (b := d) wa wb (Sum.inr.inj loc) path
  · rintro (a|b) (c|d) wa wb loc init other
    · exact h.left.initializationCoherent (a := a) (b := c) wa wb (Sum.inl.inj loc) init other
    · cases loc
    · cases loc
    exact h.right.initializationCoherent (a := b) (b := d) wa wb (Sum.inr.inj loc) init other
  exact fun path => h.noCycle path

theorem restrict (k : Nat) :
    Consistent (_root_.W2.Mask.program G (atCut k)) (_root_.W2.Mask.execution Y (atCut k)) :=
  (exactRestriction h.valid).mpr (h.backed k)

theorem cutLeft (k : Nat) (a b : A) :
    (_root_.W2.Mask.execution Y (atCut k)).cause (.inl a) (.inl b) ↔
      (_root_.W2.Mask.execution X (U k)).cause a b :=
  ⟨fun e => ⟨e.1,e.2.1,(h.leftCause a b).mp e.2.2⟩,
   fun e => ⟨e.1,e.2.1,(h.leftCause a b).mpr e.2.2⟩⟩

end Laws

#assert_proof_axioms Path.chain
#assert_proof_axioms Path.least
#assert_proof_axioms Laws.past
#assert_proof_axioms Laws.backed
#assert_proof_axioms Laws.leftCause
#assert_proof_axioms Laws.valid
#assert_proof_axioms Laws.restrict
#assert_proof_axioms Laws.cutLeft
#print axioms Laws.valid
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Fuse
