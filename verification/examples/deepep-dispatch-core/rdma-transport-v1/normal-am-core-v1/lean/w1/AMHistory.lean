import AMTime
import AMTable

/-! A run is the original X at all cuts. In particular, past-closure
refers to the actual X, never to the clock used in the proof of RF. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM
open CommVerify.EventGraph (Consistent Execution Program)
open _root_.W2.Stream
open _root_.W2.Mask (Backed Family)
open EveningC.SerialCut (Schedule program execution)
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
local notation "maskP" => _root_.W2.Mask.program
local notation "maskX" => _root_.W2.Mask.execution

section
variable {E A : Type} {s : EveningC.SerialCut.Schedule E A} {X : Execution E Nat} {R : E → E → Prop}

theorem active_order (s : EveningC.SerialCut.Schedule E A) (R : E → E → Prop) :
    ordered (maskP (program s) (active s)) R = ordered (program s) R := by
  have access : (maskP (program s) (active s)).access = s.access := by
    funext i
    by_cases on0 : active s i
    · exact ite_eq_left on0
    have eq := Classical.byContradiction (fun ne : s.access i ≠ .other => on0 ne)
    exact (ite_eq_right on0).trans eq.symm
  unfold ordered
  simp only [access]
  have off (p : E → Prop) : (fun i => p i ∧ False) = fun _ => False := by
    funext i
    exact propext ⟨And.right,False.elim⟩
  have off2 (p : E → Prop) :
      (fun i j => p i ∧ p j ∧ False) = fun _ _ => False := by
    funext i j
    exact propext ⟨fun h => h.2.2,False.elim⟩
  change ({ program s with
      access := s.access
      programOrder := R
      release := fun e => active s e ∧ False
      acquire := fun e => active s e ∧ False
      initializes := fun e => active s e ∧ False
      scopeCompatible := fun i j => active s i ∧ active s j ∧ False } : Program E A Nat) = _
  rw [off,off2]
  rfl

def FixedReads (P : Program E A Nat) (s : EveningC.SerialCut.Schedule E A) (X : Execution E Nat) :=
  ∀ r, P.access r = .read →
    EveningC.Read P X r (s.fromWrite r) (s.value (s.fromWrite r))

theorem localReads (h : _root_.W2.Open.Intervals s)
    (ok : Consistent (ordered (program s) R) X) (cover : Covers (program s) X.cause) :
    FixedReads (ordered (program s) R) s X := by
  intro r read
  have y := h.spans r read
  have step := cover _ _ ⟨y.supply,y.alias,.inl ⟨y.writer,.inl read⟩⟩
  have unique := h.fixed (restore_cause (Clocked.serial s) cover ok) read
  exact EveningC.readOf ok read step unique.1 unique.2

theorem localCoherence (h : _root_.W2.Open.Intervals s)
    (ok : Consistent (ordered (program s) R) X) (cover : Covers (program s) X.cause) :
    X.coherence = (execution s).coherence := by
  have forced (i j) (step : (execution s).coherence i j) : X.coherence i j :=
    ok.causalWritesCoherent step.1 step.2.1 step.2.2.1
      (cover i j ⟨step.2.2.2,step.2.2.1,.inl ⟨step.1,.inr step.2.1⟩⟩)
  funext i j
  apply propext
  refine ⟨?_,forced i j⟩
  intro co
  obtain ⟨wi,wj,addr⟩ := ok.coherenceTyped co
  have ne : i ≠ j := by
    rintro rfl
    exact ok.coherenceIrrefl _ co
  rcases h.ordered i j wi wj addr ne with ij | ji
  · exact ⟨wi,wj,addr,ij⟩
  exact False.elim (ok.coherenceIrrefl i
    (ok.coherenceTrans co (forced j i ⟨wj,wi,addr.symm,ji⟩)))

theorem readsTimely (h : _root_.W2.Open.Intervals s)
    (reads : FixedReads (ordered (program s) R) s X) : Timely s X := by
  intro r rd
  rw [(reads r rd).source]
  have step := (h.spans r rd).supply
  unfold EveningC.SerialCut.prior EveningC.SerialCut.lt at step
  unfold stamp
  omega

theorem weakSubcut (h : _root_.W2.Open.Intervals s) {outer : E → Prop}
    (ok : Consistent (ordered (maskP (program s) outer) R) X)
    (cover : Covers (maskP (program s) outer) X.cause)
    (k : Nat) (has : ∀ i, byCut s k i → outer i) :
    Consistent (ordered (maskP (program s) (byCut s k)) (restricted R (byCut s k)))
      (maskX X (byCut s k)) := by
  have equality := (_root_.W2.Mask.nested (program s) X has).1
  rw [← equality,← ordered_mask]
  apply (_root_.W2.Mask.exactRestriction ok).mpr
  intro r live read
  have rd := (_root_.W2.Mask.rd.mp read).2
  have y := h.spans _ rd
  have src : byCut s k (s.fromWrite r) := (_root_.W2.Mask.wr.mp
    ((_root_.W2.Stream.restriction h k).rfIsWrite (_root_.W2.Mask.rd.mpr ⟨live,rd⟩))).1
  have aux := restore_cause ((Clocked.serial s).mask outer) cover ok
  have earlier := aux.programOrderCausal (a := s.fromWrite r) (b := r)
      ⟨has _ src,has _ live,y.supply⟩
  have wr := (_root_.W2.Mask.wr (P := program s)).mpr ⟨has _ src,y.writer⟩
  have same : X.readsFrom r = s.fromWrite r := by
    apply aux.readsFromUnique read earlier
    intro z write loc
    obtain ⟨inside0,actual⟩ := _root_.W2.Mask.wr.mp write
    rcases y.separated z actual loc with hit|before|after
    · exact .inl hit
    · exact .inr (.inl (aux.causalWritesCoherent write wr (loc.trans y.alias.symm)
        (aux.programOrderCausal ⟨inside0,has _ src,before⟩)))
    exact .inr (.inr (aux.programOrderCausal ⟨has _ live,inside0,after⟩))
  rw [same]
  exact src
end

variable {B : Launch} {v : Pair.Trace B} (u : DLayout.SharedInput B)
    (cold : v.state 0 = Pair.initial B) {p : Posting v}
    {X : Execution (Event p) Nat} {R : Event p → Event p → Prop}
local notation "sch" => _root_.W2.Stream.trace u.bytes cold p

theorem cutReads {k : Nat} (ok : Consistent (ordered (prefixAt u.bytes cold p k) R) X)
    (cover : Covers (prefixAt u.bytes cold p k) X.cause) :
    FixedReads (ordered (prefixAt u.bytes cold p k) R) sch X := by
  intro r rd
  have old := restore_cause ((Clocked.serial sch).mask (byCut sch k)) cover ok
  have ans := _root_.W2.Stream.forced old rd
  exact EveningC.readOf ok rd
    (cover _ _ ⟨ans.earlier,ans.same,.inl ⟨ans.write,.inl rd⟩⟩) ans.source ans.loaded

structure LocalRun (R : Event p → Event p → Prop) (X : Execution (Event p) Nat) : Prop
    extends Tables u cold X where
  valid : Consistent (ordered (program sch) R) X
  reads : FixedReads (ordered (program sch) R) sch X
  coherence : X.coherence = (execution sch).coherence
  backed : ∀ k, Backed (program sch) X (byCut sch k)
  cuts : ∀ k, Consistent (maskP (ordered (program sch) R) (byCut sch k))
    (maskX X (byCut sch k))
  nested : ∀ k n, k ≤ n →
    maskP (maskP (ordered (program sch) R) (byCut sch n)) (byCut sch k) =
      maskP (ordered (program sch) R) (byCut sch k) ∧
    maskX (maskX X (byCut sch n)) (byCut sch k) = maskX X (byCut sch k)
  agrees : ∀ k S Y, Consistent (ordered (prefixAt u.bytes cold p k) S) Y →
    Covers (prefixAt u.bytes cold p k) Y.cause →
    ∀ i, (prefixAt u.bytes cold p k).access i = .read →
      Y.readsFrom i = X.readsFrom i ∧ Y.readValue i = X.readValue i ∧
        byCut sch k (X.readsFrom i)
  clock : Family (maskP (ordered (program sch) R) (active sch)) (maskX X (active sch))
      (date sch) (byCut sch) ↔ NoBack sch X
  possible : (∃ seen, Family (maskP (ordered (program sch) R) (active sch))
      (maskX X (active sch)) (date sch) seen) ↔ NoBack sch X

theorem runOf (ok : Consistent (ordered (program sch) R) X)
    (cover : Covers (program sch) X.cause) : LocalRun u cold R X := by
  have h := spans u.bytes cold p
  have reads := localReads h ok cover
  have time := readsTimely h reads
  have cuts := (valid_iff ok (s := sch) rfl).mpr time
  have back k := (_root_.W2.Mask.exactRestriction ok).mp (cuts k)
  have drop : Timely sch X ∧ NoBack sch X ↔ NoBack sch X :=
    ⟨And.right,fun b => ⟨time,b⟩⟩
  refine ⟨tables u cold ok,ok,reads,localCoherence h ok cover,back,cuts,?_,?_,
    (calendar ok (s := sch) rfl).trans drop,(anyCalendar ok (s := sch) rfl).trans drop⟩
  · exact fun k n le => _root_.W2.Mask.nested _ X ((_root_.W2.Stream.family h).grows k n le)
  intro k S Y good cov i rd
  obtain ⟨hit,typ⟩ := _root_.W2.Mask.rd.mp rd
  have a := cutReads u cold good cov i rd
  have b := reads i typ
  exact ⟨a.source.trans b.source.symm,a.loaded.trans b.loaded.symm,back k i hit typ⟩

theorem runPO (cover : Covers (program sch) R)
    (ok : Consistent (ordered (program sch) R) X) : LocalRun u cold R X :=
  runOf u cold ok (cover.causal ok)

theorem runActive (cover : Covers (program sch) R)
    (ok : Consistent (maskP (ordered (program sch) R) (active sch)) X) :
    LocalRun u cold (restricted R (active sch)) X := by
  rw [ordered_mask,active_order] at ok
  apply runPO u cold _ ok
  intro i j h
  have hi : active sch i := by
    change (program sch).access i ≠ .other
    rcases h.2.2 with ⟨t,_⟩ | ⟨t,_⟩ <;> rw [t] <;> decide
  have hj : active sch j := by
    change (program sch).access j ≠ .other
    rcases h.2.2 with ⟨_,t|t⟩ | ⟨_,t⟩ <;> rw [t] <;> decide
  exact ⟨hi,hj,cover _ _ h⟩

#assert_proof_axioms active_order
#assert_proof_axioms localReads
#assert_proof_axioms localCoherence
#assert_proof_axioms readsTimely
#assert_proof_axioms weakSubcut
#assert_proof_axioms cutReads
#assert_proof_axioms runOf
#assert_proof_axioms runPO
#assert_proof_axioms runActive
#print axioms runOf
end Q1.Progress.Output.Dispatch.Late.Night.AM
