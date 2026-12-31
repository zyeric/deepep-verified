import AMFieldNeeded

/-! Which observations are actually exposed by Results? A selected
read exposes its source and a cause from that source. Every completed
copy and post is selected by at least one result. Pending tickets do
not occur in this interface. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
open CommVerify.EventGraph (Execution Consistent)
open CommVerify.DeepEP.Normal (F Use XWord)
open EveningC.SerialCut (program)
open EveningC (Read)
open _root_.W2.Stream (Event Posting Ended load pull take stage fetch loadActive)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {X : Execution E Nat} {R S : E → E → Prop} {L : E → Prop} {r z : E} {n : Nat}

def Observes (s : EveningC.SerialCut.Schedule E A) (X : Execution E Nat) (r : E) :=
  X.readsFrom r = s.fromWrite r ∧ X.cause (s.fromWrite r) r

theorem readsOf (h : Read (maskP (ordered (program s) R) L) (maskX X L) r z n)
    (id : s.fromWrite r = z) : Observes s X r := by
  unfold Observes
  rw [id]
  exact ⟨h.source,h.earlier.2.2⟩

theorem withSource (ok : Consistent (ordered (program s) R) X)
    (seen : Observes s X r)
    (h : Read (maskP (ordered (program s) S) L) (maskX (least s S) L) r z n) :
    Read (maskP (ordered (program s) R) L) (maskX X L) r z n := by
  have src : s.fromWrite r = z := h.source
  obtain ⟨same,early⟩ := seen
  rw [src] at same early
  have rd : (program s).access r = .read := (_root_.W2.Mask.rd.mp h.read).2
  have value := ok.valueAgreement rd
  rw [same] at value
  exact ⟨h.read,h.write,h.same,⟨h.earlier.1,h.earlier.2.1,early⟩,same,
    value.trans h.stored,h.stored⟩
end

variable {B : Launch} {v : Pair.Trace B}

inductive Used (p : Posting v) : Event p → Prop
  | input (e : Ended v) (f : F) : Used p (load p e.issue f)
  | buffer (e : Ended v) (f : F) : Used p (pull p e.issue f)
  | peer (e : Ended v) (t : Use) (f : F) (hit : EveningC.Fields.operand f t) :
      Used p (take p e t)
  | tile (e : Ended v) (w : XWord) : Used p (stage p e w)
  | result (e : Ended v) (f : F) : Used p (fetch p e f)

variable (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (p : Posting v) {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

def ServedEdge (i j : Event p) := Edge p i j ∧ Deps.Demand p i j
def servedSteps (i j : Event p) := basis (program sch) i j ∨ ServedEdge p i j

theorem usedRead {r : Event p} (used : Used p r) : (sch).access r = .read := by
  cases used with
  | input e f => exact loadActive u.bytes cold p e.issue f
  | _ => rfl

theorem selectedReads (results : Results u cold p R X) :
    ∀ r, Used p r → Observes sch X r := by
  intro r used
  cases used with
  | input e g =>
    obtain ⟨t,hit,eq⟩ := (support g g).mp (.inl rfl)
    rw [← eq]
    have path := results (e.last+1) e (Nat.lt_succ_self _) g
    exact readsOf (s := sch) (path.route t hit).landing rfl
  | buffer e g =>
    obtain ⟨t,hit,eq⟩ := (support g g).mp (.inl rfl)
    rw [← eq]
    have path := results (e.last+1) e (Nat.lt_succ_self _) g
    exact readsOf (s := sch) (path.route t hit).bufferRead rfl
  | peer e t f hit =>
    have path := results (e.last+1) e (Nat.lt_succ_self _) f
    exact readsOf (s := sch) (path.route t hit).slotRead rfl
  | tile e w =>
    have path := results (e.last+1) e (Nat.lt_succ_self _) (.x w)
    have route := path.route (.x w) (.inr ⟨w,rfl,rfl⟩)
    exact readsOf (s := sch) (route.tileRead w rfl) rfl
  | result e f =>
    have path := results (e.last+1) e (Nat.lt_succ_self _) f
    exact readsOf (s := sch) path.snapshot rfl

theorem selectedEdges (results : Results u cold p R X) :
    ∀ i j, ServedEdge p i j → X.cause i j := by
  rintro i j ⟨edge,need⟩
  cases edge with
  | input q g =>
    obtain ⟨e,rfl⟩ := (Deps.input_iff p q g).mp need
    obtain ⟨t,hit,eq⟩ := (support g g).mp (.inl rfl)
    rw [← eq]
    exact ((results (e.last+1) e (Nat.lt_succ_self _) g).route t hit).copied.2.2
  | post x g =>
    obtain ⟨e,hit⟩ := (Deps.post_iff p x g).mp need
    have id : p.done e = x := Subtype.ext hit
    obtain ⟨t,operand,eq⟩ := (support g g).mp (.inl rfl)
    rw [← id,← eq]
    exact ((results (e.last+1) e (Nat.lt_succ_self _) g).route t operand).posted.2.2
  | save e w =>
    have r := results (e.last+1) e (Nat.lt_succ_self _) (.x w)
    exact ((r.route (.x w) (.inr ⟨w,rfl,rfl⟩)).staged w rfl).2.2
  | arg e w =>
    have r := results (e.last+1) e (Nat.lt_succ_self _) (.x w)
    exact (r.used w rfl).2.2
  | scalar e t f hit =>
    have r := results (e.last+1) e (Nat.lt_succ_self _) f
    exact (r.route t (.inl hit)).selected.2.2

theorem servedSub : ∀ i j, servedSteps u cold p i j → steps u cold p i j :=
  fun _ _ h => h.elim Or.inl (fun e => .inr e.1)

theorem served_eq : servedSteps u cold p = steps u cold p ↔
    ∀ i : _root_.W2.Stream.Issue v, Deps.Served i := by
  constructor
  · intro eq i
    have edge : steps u cold p (load p i .domain) (_root_.W2.Stream.fill p i .domain) :=
      .inr (.input i .domain)
    rw [← eq] at edge
    rcases edge with loc|d
    · exact ((depActive u cold p (.input i .domain)).2.2 loc.1.2.1).elim
    exact (Deps.input_iff p i .domain).mp d.2
  intro all
  have incl := (Deps.receipt_iff u cold p).mpr all
  funext i j
  apply propext
  refine ⟨servedSub u cold p i j,?_⟩
  intro h
  have keep := required u cold p h
  rw [← incl] at keep
  rcases keep with loc | need
  · exact .inl loc
  exact h.elim Or.inl (fun d => .inr ⟨d,need⟩)

#assert_proof_axioms readsOf
#assert_proof_axioms withSource
#assert_proof_axioms usedRead
#assert_proof_axioms selectedReads
#assert_proof_axioms selectedEdges
#assert_proof_axioms servedSub
#assert_proof_axioms served_eq
#print axioms served_eq
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder
