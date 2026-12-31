import AMOpenMap

/-! Extend the actual order of an observed prefix. The original X
can be a finite execution chosen independently of every other cut.
Copy all its causes between active endpoints, place that set before
the rest, and use the target clock only outside. The resulting
logical execution is checked against flow on w. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
open CommVerify.EventGraph (Consistent Execution)
open _root_.W2.Stream (Event Posting byCut active)
open EveningC.SerialCut (program execution prior)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

variable {B : Launch} {v w : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
    {cold : v.state 0 = Pair.initial B} {init : w.state 0 = Pair.initial B}
    {p : Posting v} {q : Posting w} {i i' : Event p} {j j' j'' : Event q}
    {R : Event p → Event p → Prop} {X : Execution (Event p) Nat}
    {same : Viability.PairedSame v w n}

def appendCause (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (X : Execution (Event p) Nat)
    (a b : Event q) :=
  (∃ i i' : Event p, Match u cold init n i a ∧ Match u cold init n i' b ∧ X.cause i i') ∨
  (¬ byCut (_root_.W2.Stream.trace u.bytes init q) n b ∧
    (byCut (_root_.W2.Stream.trace u.bytes init q) n a ∨
      prior (_root_.W2.Stream.trace u.bytes init q) a b))

noncomputable def stitch (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (n : Nat) (q : Posting w) (X : Execution (Event p) Nat) :=
  recause (execution (_root_.W2.Stream.trace u.bytes init q)) (appendCause u cold init n X)

theorem Match.cause (a : Match u cold init n i j) (b : Match u cold init n i' j')
    (X : Execution (Event p) Nat) :
    X.cause i i' ↔ (stitch u cold init n q X).cause j j' := by
  constructor
  · exact fun edge => .inl ⟨i,i',a,b,edge⟩
  rintro (⟨x,y,first,last,edge⟩|⟨out,_⟩)
  · rw [a.swap.only first.swap,b.swap.only last.swap]
    exact edge
  exact (out b.right).elim

theorem appendIrrefl (s : Slice u cold n R X) (a : Event q) :
    ¬ appendCause u cold init n X a a := by
  rintro (⟨i,i',first,last,edge⟩|⟨out,kept|before⟩)
  · have eq := first.swap.only last.swap
    subst i'
    exact s.valid.causeIrrefl i edge
  · exact out kept
  exact EveningC.SerialCut.irrefl _ before

theorem appendTrans (s : Slice u cold n R X)
    (a : appendCause u cold init n X j j') (b : appendCause u cold init n X j' j'') :
    appendCause u cold init n X j j'' := by
  rcases a with ⟨x,y,first,middle,edge⟩|⟨out,left0⟩
  · rcases b with ⟨y',z,through,last,next⟩|⟨later,_⟩
    · have eq := middle.swap.only through.swap
      subst y'
      exact .inl ⟨x,z,first,last,s.valid.causeTrans edge next⟩
    exact .inr ⟨later,.inl first.right⟩
  rcases b with ⟨_,_,atJ,_,_⟩|⟨later,here|after⟩
  · exact (out atJ.right).elim
  · exact (out here).elim
  rcases left0 with early|before
  · exact .inr ⟨later,.inl early⟩
  exact .inr ⟨later,.inr (EveningC.SerialCut.trans before after)⟩

theorem appendFlow (s : Slice u cold n R X) (kept : Keeps same p q)
    (j j' : Event q) (e : flow u init q j j') : appendCause u cold init n X j j' := by
  have order := flowSub u init q j j' e
  by_cases atJ : byCut (_root_.W2.Stream.trace u.bytes init q) n j'
  · have inside0 := activeFlow e
    have present : byCut (_root_.W2.Stream.trace u.bytes init q) n j :=
      (_root_.W2.Stream.family (_root_.W2.Stream.spans u.bytes init q)).past n j j'
        ⟨inside0.1,inside0.2,order⟩ atJ
    obtain ⟨a,left0⟩ := matchForward (u := u) kept.2 cold present
    obtain ⟨b,right0⟩ := matchForward (u := u) kept.2 cold atJ
    exact .inl ⟨a,b,left0.swap,right0.swap,left0.swap.required right0.swap kept.2 s e⟩
  exact .inr ⟨atJ,.inr order⟩

theorem stitchValid (s : Slice u cold n R X) (kept : Keeps same p q)
    (init : w.state 0 = Pair.initial B) :
    Consistent (ordered (program (_root_.W2.Stream.trace u.bytes init q)) (flow u init q)) (stitch u cold init n q X) :=
  AM.extend (_root_.W2.Stream.spans u.bytes init q) (appendFlow (init := init) s kept)
    (fun _ _ e => appendFlow (init := init) s kept _ _ (.inl e)) (appendTrans s) (appendIrrefl s)

/-- An independently chosen finite X can contain a backward cause.
It must be retained if present. It is the only obstruction to the
causal calendar of this particular extension. -/
def InOrder (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (n : Nat) (X : Execution (Event p) Nat) :=
  ∀ i j, byCut (_root_.W2.Stream.trace u.bytes cold p) n i →
    byCut (_root_.W2.Stream.trace u.bytes cold p) n j → X.cause i j →
    stamp (_root_.W2.Stream.trace u.bytes cold p) i ≤ stamp (_root_.W2.Stream.trace u.bytes cold p) j

theorem stitchClock (u : DLayout.SharedInput B) (cold : v.state 0 = Pair.initial B)
    (init : w.state 0 = Pair.initial B) (kept : Keeps same p q) (X : Execution (Event p) Nat) :
    NoBack (_root_.W2.Stream.trace u.bytes init q) (stitch u cold init n q X) ↔ InOrder u cold n X := by
  constructor
  · intro order i i' live live' edge
    obtain ⟨a,first⟩ := matchForward (u := u) kept.1 init live
    obtain ⟨b,last⟩ := matchForward (u := u) kept.1 init live'
    rw [first.rank,last.rank]
    exact order a b first.right.1 last.right.1 ((first.cause last X).mp edge)
  intro order a b atA atB edge
  change appendCause u cold init n X a b at edge
  rcases edge with ⟨x,y,first,last,h⟩ | ⟨out,earlier|step⟩
  · rw [← first.rank,← last.rank]
    exact order x y first.left last.left h
  · exact Nat.le_trans (Nat.le_of_lt ((inside atA).mp earlier))
      (Nat.le_of_not_lt fun h => out ((inside atB).mpr h))
  unfold prior EveningC.SerialCut.lt at step
  unfold stamp
  omega

theorem stitchFamily (s : Slice u cold n R X) (kept : Keeps same p q)
    (init : w.state 0 = Pair.initial B) :
    FamilyAt u init (flow u init q) (stitch u cold init n q X) ↔ InOrder u cold n X :=
  (withFlow u init (stitchValid s kept init)).1.clock.trans (stitchClock u cold init kept X)

theorem generatedFlow (u : DLayout.SharedInput B) (init : w.state 0 = Pair.initial B)
    (q : Posting w) : Generates u init q (flow u init q) := by
  rintro i j (local0|dep)
  · exact .edge (.inl local0.1)
  exact .edge (.inr dep)

#assert_proof_axioms Match.cause
#assert_proof_axioms appendIrrefl
#assert_proof_axioms appendTrans
#assert_proof_axioms appendFlow
#assert_proof_axioms stitchValid
#assert_proof_axioms stitchClock
#assert_proof_axioms stitchFamily
#assert_proof_axioms generatedFlow
#print axioms stitchValid
#print axioms stitchFamily
end Q1.Progress.Output.Dispatch.Late.Night.AM.Cross
