import EVControl

/-! Keep the controls on the actual prefix, even for a prefix whose
next effective sample has no historical value. Transfer only interpreted
fields. Unused readsFrom and readValue slots have no semantics. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open Q1.Progress.Evening (AtRead Backed)
open Q1.Progress.Evening.Monitor.AllWords (record history)
open WireLog
open CommVerify.EventGraph (Consistent)
set_option maxRecDepth 16384
set_option maxHeartbeats 4600000
variable {B : Launch} {v u : Pair.Trace B} {n i k : Nat} {a b : Node}

private theorem selected {c : D} {w : Word} {l : L}
    (ask : AtRead (v.channel c) i w l) : (v.offer i).channel = c := by
  by_cases h : (v.offer i).channel = c
  · exact h
  have quiet : (v.channel c).site i = .idle := by
    change ((v.offer i).atChannel c).site = _
    simp [Choice.atChannel,h,fresh]
  simp [AtRead,quiet,World.asks] at ask

/-- Both directions include the selected channel. An arbitrary raw lane
sample on an idle or disabled site does not produce a second event. -/
theorem stepRead (v : Pair.Trace B) (n i : Nat) (c : D) (w : Word) (l : L) (x : Nat) :
    (code v n).access (.get c w i l) = .read ∧ (run v n).readValue (.get c w i l) = x ↔
    i < n ∧ (v.offer i).channel = c ∧ (stepView v i).read B l = some (w,x) := by
  rw [rd,StepView.read_iff]
  by_cases here : (v.offer i).channel = c
  · subst c
    have same : (v.channel (v.offer i).channel).offer i = (v.offer i).offer := by
      change (v.offer i).atChannel _ = _
      simp [Choice.atChannel]
    change ((i < n ∧ AtRead _ i w l) ∧
      (v.channel (v.offer i).channel).values i w l = x) ↔ _
    rw [AtRead,Run.site,Run.values,same]
    simp only [and_assoc,true_and]
    rfl
  constructor
  · exact fun p => (here (selected p.1.2)).elim
  exact fun p => (here p.2.1).elim

theorem readAt (le : k ≤ n) : Reads v k a ↔ clock a ≤ k ∧ Reads v n a := by
  cases a with
  | put => simp [Reads]
  | get => exact ⟨fun h => ⟨h.1,Nat.lt_of_lt_of_le h.1 le,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem writeAt (le : k ≤ n) : Writes v k a ↔ clock a ≤ k ∧ Writes v n a := by
  cases a with
  | put => exact ⟨fun h => ⟨h.1,Nat.le_trans h.1 le,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  | get => simp [Writes]

theorem liveAt (le : k ≤ n) : live v n k a ↔ Writes v k a ∨ Reads v k a := by
  rw [writeAt (n := n) le,readAt (n := n) le]
  exact and_or_left

/-- The complete native execution structure at a shorter cut, including
both orders. This is not an independent ledger lookup on a second run. -/
theorem trim (ok : Backed v n) (le : k ≤ n) :
    _root_.W2.Mask.execution (run v n) (live v n k) = run v k := by
  have co : (_root_.W2.Mask.execution (run v n) (live v n k)).coherence =
      (run v k).coherence := by
    funext a b
    apply propext
    exact ⟨fun e => ⟨(writeAt le).mpr ⟨e.1.1,e.2.2.1⟩,
      (writeAt le).mpr ⟨e.2.1.1,e.2.2.2.1⟩,e.2.2.2.2⟩,
      fun e => ⟨(liveAt le).mpr (.inl e.1),(liveAt le).mpr (.inl e.2.1),
        ((writeAt le).mp e.1).2,((writeAt le).mp e.2.1).2,e.2.2⟩⟩
  have ca : (_root_.W2.Mask.execution (run v n) (live v n k)).cause =
      (run v k).cause := by
    funext a b
    apply propext
    refine ⟨fun e => ⟨(readAt le).mpr ⟨e.2.1.1,e.2.2.1⟩,e.2.2.2⟩,?_⟩
    intro edge
    have r := (readAt le).mp edge.1
    have lt := (liveAt le).mpr (.inr edge.1)
    have src : live v n k (source v b) := atCut ok k b lt (rd.mpr r.2)
    exact ⟨edge.2 ▸ src,lt,r.2,edge.2⟩
  exact congr (congrArg (CommVerify.EventGraph.Execution.mk (source v) (number v)) co) ca

private theorem valueSame (same : Viability.PairedSame v u n) (c : D) (w : Word)
    (le : k ≤ n) : w.value ((v.channel c).cut k) = w.value ((u.channel c).cut k) :=
  congrArg (fun x : World => w.value (x.cut (B.slice c))) ((same.channel c).state le)

private theorem offerSame (same : Viability.PairedSame v u n) (c : D) (lt : i < n) :
    (v.channel c).offer i = (u.channel c).offer i :=
  congrArg (fun x : Choice => x.atChannel c) (same.2 i lt)

private theorem sampleSame (same : Viability.PairedSame v u n) (c : D) (lt : i < n) :
    (v.channel c).values i = (u.channel c).values i := by
  rw [Run.values,(same.channel c).state (Nat.le_of_lt lt),offerSame same c lt]; rfl

theorem readSame (same : Viability.PairedSame v u n) (a : Node) : Reads v n a ↔ Reads u n a := by
  cases a with
  | put => exact Iff.rfl
  | get c w i l =>
    apply and_congr_right
    intro lt
    rw [AtRead,Run.site,(same.channel c).state (Nat.le_of_lt lt),offerSame same c lt]
    rfl

theorem writeSame (same : Viability.PairedSame v u n) (a : Node) : Writes v n a ↔ Writes u n a := by
  cases a with
  | get => exact Iff.rfl
  | put c w j =>
    apply and_congr_right
    intro le
    apply forall_congr'
    intro t
    apply forall_congr'
    intro lt
    rw [valueSame same c w (Nat.le_trans (Nat.le_of_lt lt) le),valueSame same c w le]

theorem sourceSame (same : Viability.PairedSame v u n) (rd0 : Reads v n a) :
    source v a = source u a ∧ number v a = number u a := by
  cases a with
  | put => exact rd0.elim
  | get c w i l =>
    have lt : i < n := rd0.1
    have recEq (k : Nat) (le : k ≤ n) :
        record (v.channel c) k w = record (u.channel c) k w := by
      unfold record
      induction k with
      | zero => simp only [history,valueSame same c w le]
      | succ k ih =>
        have last := Nat.le_trans (Nat.le_succ k) le
        simp only [history,ih last,valueSame same c w last,valueSame same c w le]
    simp only [source,number,recEq i (Nat.le_of_lt lt),sampleSame same c lt,and_self]

theorem carry (same : Viability.PairedSame v u n) :
    (∀ j : Fin n, stepAt v j = stepAt u j) ∧
    (∀ k, k ≤ n → cutAt v k = cutAt u k) ∧
    (∀ e k, live v n k e ↔ live u n k e) ∧
    (∀ e, (code v n).access e = (code u n).access e) ∧
    (∀ e, Writes v n e → (code v n).writeValue e = (code u n).writeValue e) ∧
    (∀ e, Reads v n e → (run v n).readsFrom e = (run u n).readsFrom e ∧
      (run v n).readValue e = (run u n).readValue e) ∧
    (run v n).coherence = (run u n).coherence ∧ (run v n).cause = (run u n).cause := by
  refine ⟨stepAt_across same,fun _ e => cutAt_across same e,?_,?_,?_,
    fun _ h => sourceSame same h,?_,?_⟩
  · intro e k
    exact and_congr Iff.rfl (or_congr (writeSame same e) (readSame same e))
  · intro e
    by_cases q : Reads v n e
    · simp [code,q,(readSame same e).mp q]
    have r := mt (readSame same e).mpr q
    by_cases s : Writes v n e
    · simp [code,q,r,s,(writeSame same e).mp s]
    simp [code,q,r,s,mt (writeSame same e).mpr s]
  · rintro (_|_) h
    · exact valueSame same _ _ h.1
    exact False.elim h
  · funext a b
    simp only [run,writeSame same a,writeSame same b]
  funext a b
  apply propext
  refine ⟨fun e => ⟨(readSame same b).mp e.1,(sourceSame same e.1).1.symm.trans e.2⟩,?_⟩
  intro e
  have h := (readSame same b).mpr e.1
  exact ⟨h,(sourceSame same h).1.trans e.2⟩

#assert_proof_axioms stepRead
#assert_proof_axioms readAt
#assert_proof_axioms writeAt
#assert_proof_axioms liveAt
#assert_proof_axioms trim
#assert_proof_axioms readSame
#assert_proof_axioms writeSame
#assert_proof_axioms sourceSame
#assert_proof_axioms carry
#print axioms carry
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
