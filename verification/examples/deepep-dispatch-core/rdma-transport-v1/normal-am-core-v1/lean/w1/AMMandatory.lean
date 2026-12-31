import AMFieldBoundary

/-! For Results alone, distinguish the intersection of all adequate
subrelations of flow from an adequate least subrelation. A pair lies
in that intersection exactly when deleting it from flow destroys the
guarantee. Simultaneous deletion needs its own path check. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
open _root_.W2.Stream (Event Posting)
open Reuse (dropPair)
set_option maxRecDepth 65536
set_option maxHeartbeats 17000000

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {U : E → Prop} {R : E → E → Prop} {i j : E}

inductive GuardPair (s : EveningC.SerialCut.Schedule E A) (U : E → Prop) : E → E → Prop
  | source (r) (hit : U r) : GuardPair s U (s.fromWrite r) r
  | older (r w) (hit : U r) (wr : s.access w = .write) (same : s.addr w = s.addr r)
      (early : prior s w (s.fromWrite r)) : GuardPair s U w (s.fromWrite r)
  | newer (r w) (hit : U r) (wr : s.access w = .write) (same : s.addr w = s.addr r)
      (late : prior s r w) : GuardPair s U r w

theorem guardPairs :
    (∀ r, U r → ReadGuard s R r) ↔ ∀ i j, GuardPair s U i j → Chain R i j := by
  constructor
  · intro all i j test
    cases test with
    | source r hit => exact (all j hit).source
    | older r w hit wr same early => exact (all r hit).older i wr same early
    | newer r w hit wr same late => exact (all i hit).newer j wr same late
  intro all r hit
  exact ⟨all _ _ (.source r hit),fun w wr eq lt => all _ _ (.older r w hit wr eq lt),
    fun w wr eq lt => all _ _ (.newer r w hit wr eq lt)⟩

theorem guardConflict (span : Intervals s) (reads : ∀ r, U r → s.access r = .read)
    (test : GuardPair s U i j) : localOrder (program s) i j := by
  cases test with
  | source r hit =>
    have h := span.spans j (reads j hit)
    exact ⟨h.supply,h.alias,.inl ⟨h.writer,.inl (reads j hit)⟩⟩
  | older r w hit wr eq early =>
    have h := span.spans r (reads r hit)
    exact ⟨early,eq.trans h.alias.symm,.inl ⟨wr,.inr h.writer⟩⟩
  | newer r w hit wr eq late => exact ⟨late,eq.symm,.inr ⟨reads i hit,wr⟩⟩
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R S : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def Mandatory (i j : Event p) :=
  ServedEdge p i j ∨ (basis (program sch) i j ∧ GuardPair sch (Used p) i j)

def Guarantees (R : Event p → Event p → Prop) :=
  ∀ X, Consistent (ordered (program sch) R) X → Results u cold p R X

theorem mandatorySub : ∀ i j, Mandatory u cold p i j → flow u cold p i j := by
  rintro i j (edge|⟨key,_⟩)
  · exact .inr (parent p edge.1)
  exact .inl key.1

theorem monotoneResult (test : ResultOrder u cold p R) (inc : ∀ x y, R x y → S x y) :
    ResultOrder u cold p S :=
  ⟨guardPairs.mpr (fun x y h => (guardPairs.mp test.1 x y h).enlarge inc),
    fun x y h => inc x y (test.2 x y h)⟩

theorem mustKeep (sub : ∀ x y, R x y → flow u cold p x y)
    (law : Guarantees u cold p R) : ∀ x y, Mandatory u cold p x y → R x y := by
  have tests := (universalResults u cold p sub).mp law
  rintro x y (d|⟨key,test⟩)
  · exact tests.2 x y d
  exact Deps.localDirect u cold p key R sub (guardPairs.mp tests.1 x y test)

theorem singleDrop_iff (a b : Event p) :
    Guarantees u cold p (dropPair (flow u cold p) a b) ↔ ¬ Mandatory u cold p a b := by
  let T := dropPair (flow u cold p) a b
  have sub : ∀ x y, T x y → flow u cold p x y := fun _ _ h => h.1
  constructor
  · exact fun law hit => (mustKeep u cold p sub law a b hit).2 rfl rfl
  intro absent
  apply (universalResults u cold p sub).mpr
  by_cases key : basis (program sch) a b
  · refine ⟨guardPairs.mpr ?_,?_⟩
    · intro x y test
      have loc := guardConflict (_root_.W2.Stream.spans u.bytes cold p)
        (fun _ h => usedRead u cold p h) test
      refine .edge ⟨.inl loc,?_⟩
      intro left right
      subst x y
      exact absent (.inr ⟨key,test⟩)
    intro x y d
    refine ⟨.inr (parent p d.1),?_⟩
    intro left right
    subst x y
    exact absent (.inl d)
  have weak : ∀ x y, servedSteps u cold p x y → flow u cold p x y :=
    fun x y h => inFlow u cold p x y (servedSub u cold p x y h)
  have full := (localResults_iff u cold p weak).mpr (fun _ _ h => h)
  have tests := (universalResults u cold p weak).mp (fun Y ok => (full Y ok).2)
  apply monotoneResult u cold p tests
  intro x y h
  refine ⟨weak x y h,?_⟩
  intro left right
  subst x y
  exact h.elim key (fun d => absent (.inl d))

theorem mandatory_iff (a b : Event p) :
    Mandatory u cold p a b ↔ ∀ R : Event p → Event p → Prop,
      (∀ i j, R i j → flow u cold p i j) → Guarantees u cold p R → R a b := by
  refine ⟨fun h _ sub law => mustKeep u cold p sub law a b h,?_⟩
  intro forced
  apply Classical.byContradiction
  intro absent
  have law := (singleDrop_iff u cold p a b).mpr absent
  exact (forced (dropPair (flow u cold p) a b) (fun _ _ h => h.1) law).2 rfl rfl

theorem leastResult_iff :
    (∃ R : Event p → Event p → Prop,
      (∀ i j, R i j → flow u cold p i j) ∧ Guarantees u cold p R ∧
      ∀ T : Event p → Event p → Prop, (∀ i j, T i j → flow u cold p i j) →
        Guarantees u cold p T → ∀ i j, R i j → T i j) ↔
    ResultOrder u cold p (Mandatory u cold p) := by
  constructor
  · rintro ⟨R,sub,law,smallest⟩
    apply monotoneResult u cold p ((universalResults u cold p sub).mp law)
    exact fun i j h => (mandatory_iff u cold p i j).mpr
      (fun T inc sat => smallest T inc sat i j h)
  intro tests
  exact ⟨_,mandatorySub u cold p,(universalResults u cold p (mandatorySub u cold p)).mpr tests,
    fun _ inc law => mustKeep u cold p inc law⟩

#assert_proof_axioms guardPairs
#assert_proof_axioms guardConflict
#assert_proof_axioms mandatorySub
#assert_proof_axioms monotoneResult
#assert_proof_axioms mustKeep
#assert_proof_axioms singleDrop_iff
#assert_proof_axioms mandatory_iff
#assert_proof_axioms leastResult_iff
#print axioms mandatory_iff
#print axioms leastResult_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
