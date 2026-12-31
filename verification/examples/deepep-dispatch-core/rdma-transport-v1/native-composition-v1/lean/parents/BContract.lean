import BLifecycle
import BResidual

/-! Public same-clock theorem for the real cold run and for a retained
finite prefix. The clock counts offers, not changes in a projection. -/
namespace Q1.Progress.Native.Joint
open Extra.Fifo (history submitted landed issued applied)
variable {B : Launch} {c : D} {u : Run (B.slice c)} {v : Pair.Trace B}
variable {p : List Choice} {z : Pair.State} {i n : Nat}

structure Evidence (B : Launch) (c : D) (u : Run (B.slice c)) (n : Nat) : Prop
    extends Together B c u n where
  pack : ∀ i, i < n → ∀ d s t, CreditBridge.Pack u s t i → t ∈ (B.slice c).tokens d s →
    4 ≤ (B.slice c).ticket d s t → ∃ j g h w m, Permitted B c u d s t i j g h w m
  bitmap : ∀ d s q, CreditBridge.covered (u.state n) d s q → VerifiedTicket B c u d s q n
  fifo : ∀ d s,
    history (submitted u d s) n = history (landed u d s) n ++ ((u.state n).wire d s).data ∧
    history (issued u d s) n = history (applied u d s) n ++ ((u.state n).wire d s).grants

theorem evidence (cold : u.state 0 = World.initial (B.slice c))
    (proof : Together B c u n) : Evidence B c u n := by
  refine ⟨proof,?_,fun _ _ _ => atBitmap cold proof.author,?_⟩
  · intro i lt d s t pack hit big
    obtain ⟨j,g,h,w,m,bill⟩ := receipt cold proof.author lt pack hit big
    exact ⟨j,g,h,w,m,permitted cold bill⟩
  · intro d s
    have histories := Extra.Fifo.all u d s n
    rw [cold] at histories
    exact histories

structure AtTime (v : Pair.Trace B) (n : Nat) : Prop where
  exactPrefix : Global B (tape v.offer n) (v.state n)
  archive : At Combined v n
  channels : ∀ c, Evidence B c (v.channel c) n

theorem safeAt (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) (n) : AtTime v n := by
  obtain ⟨ok,rows⟩ := all v cold n
  exact ⟨allChannels v cold n,ok,fun c => evidence (coldChannel v cold c) (rows c)⟩

/-- Safety on an arbitrary finite replay. For each realization of that
very tape the result is about its own actual clock, including idle sites. -/
theorem arbitrary (run : Global B p z) :
    Combined B p z ∧
    (∃ v : Pair.Trace B, v.state 0 = Pair.initial B ∧ tape v.offer p.length = p ∧
      v.state p.length = z ∧ AtTime v p.length) ∧
    ∀ v : Pair.Trace B, v.state 0 = Pair.initial B → tape v.offer p.length = p →
      v.state p.length = z ∧ ∀ j, j ≤ p.length → AtTime v j := by
  obtain ⟨start,keep,whereAt⟩ := preserve run
  refine ⟨prefixes run,⟨_,start,keep,whereAt,safeAt _ start _⟩,?_⟩
  intro v init actual
  have replay := allChannels v init p.length
  rw [actual] at replay
  exact ⟨Option.some.inj (replay.symm.trans run),fun j _ => safeAt v init j⟩

structure Advance (v : Pair.Trace B) (c : D) (i : Nat) : Prop where
  selected : Chosen v c i
  effective : Effective v c i
  pre : AtTime v i
  post : AtTime v (i+1)
  reason : (∃ d s, commonAt v c d s i ≠ commonAt v c d s (i+1)) ∨
    ((∀ d s, commonAt v c d s i = commonAt v c d s (i+1)) ∧
      Internal ((v.channel c).cut i) ((v.channel c).cut (i+1)))

theorem advance (cold : v.state 0 = Pair.initial B) (move : Effective v c i) : Advance v c i :=
  ⟨engaged move,move,safeAt _ cold _,safeAt _ cold _,classifyEffect move⟩

structure End (v : Pair.Trace B) (n : Nat) : Prop extends AtTime v n where
  done : v.Finished n
  histories : ∀ c d s,
    history (submitted (v.channel c) d s) n = history (landed (v.channel c) d s) n ∧
    history (issued (v.channel c) d s) n = history (applied (v.channel c) d s) n
  tickets : ∀ c d s q, q < (B.slice c).total d s → VerifiedTicket B c (v.channel c) d s q n

theorem atEnd (cold : v.state 0 = Pair.initial B) (finish : v.Finished n) : End v n :=
  ⟨safeAt v cold n,finish,Extra.exactHistory v cold finish,delivered cold finish⟩

structure Contract (v : Pair.Trace B) : Prop where
  cold : v.state 0 = Pair.initial B
  every : ∀ n, AtTime v n
  change : ∀ c n, ¬ Complete (B.slice c) ((v.channel c).cut n) →
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → (v.channel c).cut j = (v.channel c).cut n) ∧ Advance v c i
  shared : ∀ c d s n, ¬ Settled ((B.slice c).total d s) (commonAt v c d s n) →
    ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → commonAt v c d s j = commonAt v c d s n) ∧
      Advance v c i ∧ commonAt v c d s i ≠ commonAt v c d s (i+1)
  finish : Eventually (End v)

/-- Same externally specified execution. All safety is also available
through safeAt without the four fairness premises. -/
theorem contract (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) (fair : v.Fair) :
    Contract v := by
  refine ⟨cold,safeAt _ cold,?_,?_,?_⟩
  · intro c n off
    obtain ⟨i,le,eq,move⟩ := active v fair c n off
    exact ⟨i,le,eq,advance cold move⟩
  · intro c d s n off
    obtain ⟨i,le,eq,diff,move,_⟩ := sharedChange v fair c d s n off
    exact ⟨i,le,eq,advance cold move,Ne.symm diff⟩
  · obtain ⟨n,forever⟩ := sustained v cold fair
    exact ⟨n,fun j hj => atEnd cold (forever j hj)⟩

structure Continuation (B : Launch) (p : List Choice) (z : Pair.State) (v : Pair.Trace B) : Prop where
  same : tape v.offer p.length = p
  anchor : v.state p.length = z
  fair : v.Fair
  properties : Contract v
  suffix : ∃ j q, p.length < j ∧ q ≠ [] ∧ tape v.offer j = p ++ q ∧
    CommVerify.replay (Pair.tick B) q z = some (v.state j) ∧ End v j

theorem continuation (run : Global B p z) : Continuation B p z (extend B p) := by
  have out := extension run
  obtain ⟨j,q,lt,ne,keep,ran,fin,_⟩ := out.suffix
  exact ⟨out.keep,out.anchor,out.fair,contract _ out.cold out.fair,
    j,q,lt,ne,keep,ran,atEnd out.cold fin⟩

theorem extendAny (w : Pair.Trace B) (cold : w.state 0 = Pair.initial B) (n) :
    ∃ v, Continuation B (tape w.offer n) (w.state n) v ∧
      ∀ j, j ≤ n → tape v.offer j = tape w.offer j ∧ v.state j = w.state j := by
  have out := continuation (allChannels w cold n)
  have eq := out.same
  rw [tape_length] at eq
  exact ⟨_,out,agrees out.properties.cold cold eq⟩

#assert_proof_axioms evidence
#assert_proof_axioms safeAt
#assert_proof_axioms arbitrary
#assert_proof_axioms advance
#assert_proof_axioms atEnd
#assert_proof_axioms contract
#assert_proof_axioms continuation
#assert_proof_axioms extendAny
end Q1.Progress.Native.Joint
