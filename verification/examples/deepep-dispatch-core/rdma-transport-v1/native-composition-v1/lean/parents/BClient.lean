import BDrain
import BFailure
import BContrast
import BResidualTrial

/-! Public combined clients. The proof argument for A is instantiated
by the sealed theorems imported via BJoint. There is no simulation oracle. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {v : Pair.Trace B} {c : D} {n i : Nat}
variable {p : List Choice} {z : Pair.State}

theorem localChange (cold : v.state 0 = Pair.initial B) (k : Work)
    (scheduled : (v.channel c).Schedules k) (load : Extra.Local.Load (v.channel c) k)
    (ready : Ready (B.slice c) ((v.channel c).cut n) k) :
    ∃ j, n ≤ j ∧ (∀ b, n ≤ b → b ≤ j → (v.channel c).cut b = (v.channel c).cut n) ∧
      Advance v c j := by
  obtain ⟨j,le,same,move,_⟩ := localResponse v cold c k n scheduled load ready
  exact ⟨j,le,same,advance cold move⟩

theorem fairChannel (cold : v.state 0 = Pair.initial B) (fair : (v.channel c).Fair) :
    (∀ n, ¬ Complete (B.slice c) ((v.channel c).cut n) →
      ∃ i, n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → (v.channel c).cut j = (v.channel c).cut n) ∧ Advance v c i) ∧
    Eventually (fun j => AtTime v j ∧ Complete (B.slice c) ((v.channel c).cut j) ∧
      ∀ k, j ≤ k → v.state k c = v.state j c) := by
  constructor
  · intro n off
    obtain ⟨j,h,eq,grows,strict⟩ := changeOn (v.channel c) fair n off
    have picked : (v.offer j).channel = c := by
      apply Classical.byContradiction
      intro away
      exact strict (congrArg (fun x : World => x.cut (B.slice c)) (Pair.isolated (v.step j) c away))
    exact ⟨j,h,eq,advance cold ⟨picked,grows,strict,fun e ne =>
      Pair.isolated (v.step j) e (fun same => ne (same.symm.trans picked))⟩⟩
  · obtain ⟨j,allDone⟩ := fair.terminates
    exact ⟨j,fun i hi => ⟨safeAt _ cold _,allDone i hi,(v.channel c).stays (allDone i hi)⟩⟩

theorem conditional (cold : v.state 0 = Pair.initial B)
    (base : ∀ c, Extra.Window.Base (v.channel c))
    (flags : ∀ c d r, Extra.VoteAt (v.channel c) d r)
    (reports : ∀ c d r s, 4 < (B.slice c).total d s → Extra.Window.Column (v.channel c) d r s) :
    Contract v := by
  obtain ⟨j,done⟩ := (mixed v cold base flags reports).finish
  exact contract v cold fun c => fairAfter ((done j (Nat.le_refl _)).1.complete c)

theorem progress (ran : Global B p z) :
    Combined B p z ∧
    ∃ w, Continuation B p z w ∧
      (∀ c, ¬ Complete (B.slice c) ((z c).cut (B.slice c)) →
        ∃ i, p.length ≤ i ∧
          (∀ k, p.length ≤ k → k ≤ i → (w.channel c).cut k = (z c).cut (B.slice c)) ∧
          Advance w c i) ∧
      ∀ j, j ≤ p.length → tape w.offer j = p.take j ∧ AtTime w j := by
  have out := continuation ran
  let w := extend B p
  have eq (c) : (w.channel c).cut p.length = (z c).cut (B.slice c) :=
    congrArg (fun st : Pair.State => (st c).cut (B.slice c)) out.anchor
  refine ⟨prefixes ran,w,out,?_,?_⟩
  · intro c
    rw [← eq c]
    exact out.properties.change _ _
  · intro j le
    exact ⟨by rw [← take_tape w.offer le,out.same],out.properties.every j⟩

structure CompleteHistory (v : Pair.Trace B) (N : Nat) : Prop extends End v N where
  allRows : ∀ c d s q, q < (B.slice c).total d s →
    ∃ t j f z p l, Delivered B c (v.channel c) d s q N t j f z p l
  allWraps : ∀ c d s q, 4 ≤ q → q < (B.slice c).total d s →
    ∃ x, Epoch B c (v.channel c) d s q N x

theorem completeHistory (cold : v.state 0 = Pair.initial B) (done : End v n) :
    CompleteHistory v n :=
  ⟨done,fun _ _ _ _ => done.everyRow cold,fun c d s q big lt => (done.tickets c d s q lt).epoch big⟩

/-- Single actual run, all finite times, arbitrary retained prefix and
fair end-to-end conclusion. Fairness is used only in the third field. -/
theorem combined (v : Pair.Trace B) (cold : v.state 0 = Pair.initial B) :
    (∀ n, AtTime v n) ∧
    (∀ n, ∃ w, Continuation B (tape v.offer n) (v.state n) w ∧
      ∀ j, j ≤ n → tape w.offer j = tape v.offer j ∧ w.state j = v.state j) ∧
    (v.Fair → Contract v ∧ Eventually (CompleteHistory v)) := by
  refine ⟨safeAt v cold,extendAny v cold,fun fair => ?_⟩
  have out := contract v cold fair
  obtain ⟨k,done⟩ := out.finish
  exact ⟨out,k,fun n ge => completeHistory cold (done n ge)⟩

#assert_proof_axioms localChange
#assert_proof_axioms fairChannel
#assert_proof_axioms conditional
#assert_proof_axioms progress
#assert_proof_axioms completeHistory
#assert_proof_axioms combined
end Q1.Progress.Native.Joint
