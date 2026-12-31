import BFork
import BFirstEnd

namespace Q1.Progress.Native.Joint
open Routed (recorded)
variable {v w : Pair.Trace recorded} {c e : D} {p : List Choice} {z : Pair.State}
variable {N : Nat} {x y : Stamp}

structure ArchivedFork (p : List Choice) (z : Pair.State) (c e : D)
    (v w : Pair.Trace recorded) (x y : Stamp) : Prop where
  paths : Fork recorded p z c e v w
  atFour : p.length = x.mark+1
  future : x.mark < y.issue ∧ x.amount + 2 ≤ y.amount ∧
    x.amount < cache (v.channel c) 0 0 y.token (y.pack+1)
  eight : ∃ n, Epoch recorded c (v.channel c) 0 0 8 n y
  before : ∀ g : Pair.Trace recorded, Realizes g p →
    Epoch recorded c (g.channel c) 0 0 4 p.length x ∧ Routes g c x ∧
      ∀ j x', Epoch recorded c (g.channel c) 0 0 4 j x' → x = x'

theorem recordedForkAt (cold : v.state 0 = Pair.initial recorded) (fair : v.Fair)
    (done : Recorded v N) (different : c ≠ e) :
    ∃ p z w x y, ArchivedFork p z c e v w x y := by
  obtain ⟨x,y,first,last,_,gap⟩ := done.dense c
  let p := tape v.offer (x.mark+1)
  have count : p.length = x.mark+1 := tape_length _ _
  have base : Realizes v p := ⟨cold,by rw [count]⟩
  have ran := allChannels v cold p.length
  rw [base.keeps] at ran
  have init := coldChannel v cold c
  have incomplete : ¬ Complete (recorded.slice c) ((v.channel c).cut p.length) := by
    intro finished
    have below := (recorded.slice c).ticket_lt last.original.hit
    rw [last.original.ticket] at below
    obtain ⟨_,_,_,f,lt,inst⟩ := ticket init (CreditBridge.safe _ init _) finished below
    have eq := (inst.unique last.installed).2.2.2
    have later := last.aligned
    omega
  have atCut : Epoch recorded c (v.channel c) 0 0 4 p.length x :=
    { first with marked := by omega }
  refine ⟨p,_,_,x,y,forkAt ran (continueAt cold fair base.keeps) different incomplete,count,gap,⟨_,last⟩,?_⟩
  have on : CreditBridge.covered (v.state p.length c) 0 0 4 := by
    rw [count]
    exact first.installed.marked.fresh.2
  obtain ⟨x',every⟩ := finiteEpoch ran (Nat.le_refl _) on
  have same := (every v base).2 _ _ atCut
  subst x'
  intro g r
  obtain ⟨old,only⟩ := every g r
  have previous := old p.length (Nat.le_refl _)
  exact ⟨previous,previous.routes,only⟩

theorem archivedFork (different : c ≠ e) :
    ∃ p z w x y, ArchivedFork p z c e (Execute.actual recorded) w x y := by
  obtain ⟨n,every⟩ := (Execute.all recorded).2
  exact recordedForkAt rfl (Execute.fair recorded) (recordedEnd (every n (Nat.le_refl _)).toEnd) different

#assert_proof_axioms recordedForkAt
#assert_proof_axioms archivedFork
end Q1.Progress.Native.Joint
