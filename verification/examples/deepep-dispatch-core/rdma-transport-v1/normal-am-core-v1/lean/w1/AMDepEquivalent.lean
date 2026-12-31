import AMMinimal

/-! Semantic minimality. The full execution class, or the independent
execution class at a fixed cut, detects exactly which essential edges
must be retained. Necessity uses an actual least execution, including
on subgraphs where a source is no longer forced. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
open CommVerify.EventGraph (Consistent Execution Program)
open EveningC.SerialCut (program prior execution irrefl)
open _root_.W2.Stream (Event Posting byCut active)
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A V : Type} {s : EveningC.SerialCut.Schedule E A}
    {R T : E → E → Prop}

theorem anyLeast (span : _root_.W2.Open.Intervals s)
    (sub : ∀ i j, R i j → prior s i j) :
    Consistent (ordered (program s) R) (least s R) := by
  apply revise (P := program s) (R := (program s).programOrder)
    (X := execution s) (S := R) (T := Chain R) span.consistent
  · exact fun _ _ e => .edge e
  · exact fun _ _ rel => False.elim rel
  · exact fun a b => .join a b
  · exact fun _ h => irrefl _ (h.clock sub)
  exact fun _ _ h _ => h.clock sub

theorem sameClass (P : Program E A V) (sub : ∀ i j, R i j → T i j)
    (reach : ∀ i j, T i j → Chain R i j) (X : Execution E V) :
    Consistent (ordered P R) X ↔ Consistent (ordered P T) X := by
  constructor
  · intro ok
    exact revise (P := P) (R := R) (S := T) (T := X.cause) ok
      (fun i j e => (reach i j e).causal ok) (fun r => ok.directSyncCausal (r := r))
      ok.causeTrans ok.causeIrrefl (fun _ _ h _ => h)
  exact weaken (P := ordered P T) (R := R) sub

theorem keepPath {live : E → Prop} {i j : E}
    (kept : ∀ x y, T x y → live y → live x ∧ R x y) (path : Chain T i j)
    (on0 : live j) : live i ∧ Chain (restricted R live) i j := by
  induction path with
  | edge h =>
    obtain ⟨a,e⟩ := kept _ _ h on0
    exact ⟨a,.edge ⟨a,on0,e⟩⟩
  | join _ _ left right =>
    obtain ⟨a,last⟩ := right on0
    obtain ⟨b,first⟩ := left a
    exact ⟨b,.join first last⟩
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) (p : Posting v)
    {R : Event p → Event p → Prop} {live : Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def Closed (live : Event p → Prop) :=
  ∀ i j, flow u cold p i j → live j → live i

def SameOn (R : Event p → Event p → Prop) (live : Event p → Prop) :=
  ∀ X, Consistent (maskP (ordered (program sch) R) live) X ↔
    Consistent (maskP (ordered (program sch) (flow u cold p)) live) X

theorem chronological (sub : ∀ i j, R i j → flow u cold p i j) :
    ∀ i j, R i j → prior sch i j :=
  fun i j h => flowSub u cold p i j (sub i j h)

theorem global_iff (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ X, Consistent (ordered (program sch) R) X ↔
      Consistent (ordered (program sch) (flow u cold p)) X) ↔
    ∀ i j, essential u cold p i j → R i j := by
  rw [← minimal u cold p sub]
  constructor
  · intro eq
    have ok := anyLeast (_root_.W2.Stream.spans u.bytes cold p) (chronological u cold p sub)
    exact fun i j e => ((eq _).mp ok).programOrderCausal (linksFlow u cold p i j e)
  intro g
  exact sameClass (program sch) sub (fun _ _ h => coversFlow u cold p g h)

theorem closedLeast (sub : ∀ i j, R i j → flow u cold p i j)
    (past : Closed u cold p live) :
    Consistent (maskP (ordered (program sch) R) live) (maskX (least sch R) live) := by
  have span := _root_.W2.Stream.spans u.bytes cold p
  have ok := anyLeast span (chronological u cold p sub)
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro r top read
  have edge := (basis_source (i := (sch).fromWrite r) (j := r) span read).mpr rfl
  exact past _ _ (.inl edge.1) top

theorem mask_iff (sub : ∀ i j, R i j → flow u cold p i j)
    (past : Closed u cold p live) :
    SameOn u cold p R live ↔ ∀ i j, essential u cold p i j → live j → R i j := by
  constructor
  · intro eq i j edge top
    have ok := (eq _).mp (closedLeast u cold p sub past)
    have e := included u cold p i j edge
    have cause := ok.programOrderCausal (a := i) (b := j) ⟨past i j e top,top,e⟩
    exact essential_direct u cold p edge R sub cause.2.2
  intro kept X
  rw [ordered_mask,ordered_mask]
  apply sameClass
  · exact fun x y e => ⟨e.1,e.2.1,sub x y e.2.2⟩
  intro x y e
  have path := coversFlow u cold p (generates u cold p) e.2.2
  exact (keepPath (R := R) (T := essential u cold p) (live := live)
    (fun a b h top => ⟨past a b (included u cold p a b h) top,kept a b h top⟩)
    path e.2.1).2

theorem cutClosed (k : Nat) : Closed u cold p (byCut sch k) := by
  rintro i j (edge|dep) top
  · exact (_root_.W2.Stream.family (_root_.W2.Stream.spans u.bytes cold p)).past k i j
      ⟨left_active edge,top.1,edge.1⟩ top
  exact depsInside u cold p dep top

theorem cut_iff (sub : ∀ i j, R i j → flow u cold p i j) (k : Nat) :
    SameOn u cold p R (byCut sch k) ↔
    ∀ i j, essential u cold p i j → byCut sch k j → R i j :=
  mask_iff u cold p sub (cutClosed u cold p k)

theorem flowLive {i j : Event p} (edge : flow u cold p i j) : active sch j := by
  rcases edge with loc | dep
  · have acc : (sch).access j = .read ∨ (sch).access j = .write :=
      loc.2.2.elim And.right (fun h => .inr h.2)
    unfold active
    rcases acc with rd|wr
    · rw [rd]
      decide
    rw [wr]
    decide
  exact (depActive u cold p dep).2.1

theorem allCuts_iff (sub : ∀ i j, R i j → flow u cold p i j) :
    (∀ k, SameOn u cold p R (byCut sch k)) ↔ Generates u cold p R := by
  rw [minimal u cold p sub]
  constructor
  · intro eq i j edge
    have on0 := flowLive u cold p (included u cold p i j edge)
    exact (cut_iff u cold p sub (stamp sch j + 1)).mp (eq _) i j edge
      ((inside on0).mpr (Nat.lt_succ_self _))
  exact fun kept k => (cut_iff u cold p sub k).mpr (fun i j edge _ => kept i j edge)

#assert_proof_axioms anyLeast
#assert_proof_axioms sameClass
#assert_proof_axioms keepPath
#assert_proof_axioms chronological
#assert_proof_axioms global_iff
#assert_proof_axioms closedLeast
#assert_proof_axioms mask_iff
#assert_proof_axioms cutClosed
#assert_proof_axioms cut_iff
#assert_proof_axioms flowLive
#assert_proof_axioms allCuts_iff
#print axioms cut_iff
#print axioms global_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.Deps
