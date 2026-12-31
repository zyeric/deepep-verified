import AMSourcePossible

/-! A forced RF identity does not always force its supply cause.
With a preceding generation it does. Otherwise excluding every
future source suffices and no incoming cause is needed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
open CommVerify.EventGraph (Consistent)
open EveningC.SerialCut (program prior)
open _root_.W2.Open (Intervals)
set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

variable {E A : Type} {s : EveningC.SerialCut.Schedule E A}
    {R : E → E → Prop} {r : E}

def Older (s : EveningC.SerialCut.Schedule E A) (r w : E) :=
  s.access w = .write ∧ s.addr w = s.addr r ∧ prior s w (s.fromWrite r)

def LaterBlocked (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) (r : E) :=
  ∀ w, s.access w = .write → s.addr w = s.addr r → prior s r w → Chain R r w

def OnlyRF (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) (r : E) :=
  ∀ X, Consistent (ordered (program s) R) X → X.readsFrom r = s.fromWrite r

theorem oldWhenMissing (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read)
    (has : ∃ w, Older s r w) (miss : ¬ Chain R (s.fromWrite r) r) :
    ∃ w, Older s r w ∧ Possible s R r w := by
  have h := span.spans r rd
  obtain ⟨gen,inc,_⟩ := rank
  have cap (w) (hit : Older s r w) : gen w < gen (s.fromWrite r) :=
    inc w _ hit.1 h.writer (hit.2.1.trans h.alias.symm) hit.2.2
  obtain ⟨w,hit,top⟩ :=
    WriterOrder.bounded (Older s r) gen has (gen (s.fromWrite r)) cap
  refine ⟨w,hit,hit.1,hit.2.1,?_,?_⟩
  · intro reverse
    exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans (reverse.clock sub)
      (EveningC.SerialCut.trans hit.2.2 h.supply))
  intro z wr same first last
  rcases h.separated z wr same with eq|earlier|after
  · rw [eq] at last
    exact miss last
  · have high := top z ⟨wr,same,earlier⟩
    have low := inc w z hit.1 wr (hit.2.1.trans same.symm) (first.clock sub)
    exact Nat.not_lt_of_ge high low
  exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans after (last.clock sub))

theorem oldForcesSupply (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read)
    (has : ∃ w, Older s r w) (fixed : OnlyRF s R r) : Chain R (s.fromWrite r) r := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨w,before,can⟩ := oldWhenMissing span rank sub rd has miss
  have id := (sourceOnly span rank sub rd (s.fromWrite r)).mp fixed w can
  have strict := before.2.2
  rw [id] at strict
  exact EveningC.SerialCut.irrefl _ strict

theorem onlyRF_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read) :
    OnlyRF s R r ↔ LaterBlocked s R r ∧ ((∃ w, Older s r w) → ReadGuard s R r) := by
  have h := span.spans r rd
  constructor
  · intro fixed
    constructor
    · intro w wr eq late
      apply Classical.byContradiction
      intro miss
      obtain ⟨X,_,_,ok,src,_⟩ := futureSource span sub rd wr eq late miss
      have early := h.supply
      rw [(fixed X ok).symm.trans src] at early
      exact EveningC.SerialCut.irrefl _ (EveningC.SerialCut.trans early late)
    intro has
    have supply := oldForcesSupply span rank sub rd has fixed
    exact (read_iff span rank sub rd).mp (fun X ok => ⟨fixed X ok,supply.causal ok⟩)
  rintro ⟨block,need⟩ X ok
  have wr := ok.rfIsWrite (r := r) rd
  have same := ok.rfSameAddress (r := r) rd
  rcases h.separated _ wr same with eq|before|after
  · exact eq
  · exact (guardedRead span ok rd (need ⟨_,wr,same,before⟩)).1
  exact (ok.noFutureSource rd ((block _ wr same after).causal ok) rfl).elim

theorem firstRF_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read)
    (none : ¬ ∃ w, Older s r w) :
    OnlyRF s R r ↔ LaterBlocked s R r :=
  (onlyRF_iff span rank sub rd).trans ⟨And.left,fun h => ⟨h,fun x => (none x).elim⟩⟩

theorem laterRF_iff (span : Intervals s) (rank : Ranked (program s))
    (sub : ∀ i j, R i j → prior s i j) (rd : s.access r = .read)
    (has : ∃ w, Older s r w) :
    OnlyRF s R r ↔ ReadGuard s R r :=
  (onlyRF_iff span rank sub rd).trans ⟨fun h => h.2 has,fun g => ⟨g.newer,fun _ => g⟩⟩

#assert_proof_axioms oldWhenMissing
#assert_proof_axioms oldForcesSupply
#assert_proof_axioms onlyRF_iff
#assert_proof_axioms firstRF_iff
#assert_proof_axioms laterRF_iff
#print axioms onlyRF_iff
#print axioms laterRF_iff
end Q1.Progress.Output.Dispatch.Late.Night.AM.FieldOrder.CutOrder
