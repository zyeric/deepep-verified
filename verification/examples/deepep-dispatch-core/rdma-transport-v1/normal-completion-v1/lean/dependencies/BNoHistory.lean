import BShifted

namespace Q1.Progress.Native.Joint.Swap
variable {B : Launch} {v w : Pair.Trace B} {c d : D} {s : S} {q i n : Nat}

theorem marked (cold : v.state 0 = Pair.initial B) (reuse : 4 ≤ q) (lt : i < n)
    (install : CreditBridge.Mark (v.channel c) d s i q) :
    ∃ x, Epoch B c (v.channel c) d s q n x ∧ x.mark = i := by
  have on := CreditBridge.coveredMono (v.channel c) d s lt install.2
  obtain ⟨x,old⟩ := (((safeAt v cold n).channels c).bitmap d s q on).epoch reuse
  exact ⟨x,old,markUnique old.installed.marked.fresh install⟩

theorem different (i : Nat) : side i ≠ side (i+1) := by
  intro eq
  have h : i%2 = (i+1)%2 := congrArg Fin.val eq
  omega

open Routed (recorded)
open Observe (whole)

structure Collision (c : D) (v w : Pair.Trace recorded) (n : Nat) (x y : Stamp) : Prop where
  fair : v.Fair ∧ w.Fair
  safe : Contract v ∧ Contract w
  swap : Swapped v w x.mark
  equal : ∀ j, n ≤ j → v.state j = w.state j
  different : tape v.offer n ≠ tape w.offer n
  notDone : ¬ Complete (recorded.slice c) ((v.channel c).cut n)
  valid : AtTime v n ∧ AtTime w n
  first : Epoch recorded c (v.channel c) 0 0 4 n x
  second : Epoch recorded c (w.channel c) 0 0 4 n y
  clock : x.mark+1 = y.mark ∧ y.mark+1 = n

theorem collision (c : D) : ∃ w n x y, Collision c whole w n x y := by
  obtain ⟨n,done⟩ := (Execute.all recorded).2
  obtain ⟨x,future,old,next,_,gap⟩ := (recordedEnd (done n (Nat.le_refl _)).toEnd).dense c
  have first : Epoch recorded c (whole.channel c) 0 0 4 (x.mark+2) x :=
    { old with marked := by omega }
  have diff : (whole.offer x.mark).channel ≠ (whole.offer (x.mark+1)).channel := different x.mark
  let w := swap whole x.mark diff
  have perm : Swapped whole w x.mark := made _ diff
  have install := perm.delayed first.installed.chosenAt.2.2.select first.installed.marked.fresh
  obtain ⟨y,second,time⟩ := marked (perm.init rfl) (Nat.le_refl _) (Nat.lt_succ_self _) install
  obtain ⟨_,other,yes,left,a,b⟩ := perm.equallySafe rfl (Execute.fair recorded) (Nat.le_refl _)
  refine ⟨w,x.mark+2,x,y,⟨Execute.fair _,perm.fair.mp (Execute.fair _)⟩,⟨yes,left⟩,perm,
    fun _ late => (perm.after late).symm,other,?_,⟨a,b⟩,first,second,time.symm,by omega⟩
  intro complete
  have below := (recorded.slice c).ticket_lt next.original.hit
  rw [next.original.ticket] at below
  have init := coldChannel whole rfl c
  obtain ⟨_,_,_,f,lt,inst⟩ := ticket init (CreditBridge.safe _ init _) complete below
  have same := (inst.unique next.installed).2.2.2
  have steps := next.aligned
  omega

/-- Even the complete Pair world and the length, on fair executions,
do not determine the mark time of the first reuse of slot 0 (ticket 4). -/
theorem notStateOnly (c : D) :
    ¬ ∃ lookup : Nat → Pair.State → Nat, ∀ (v : Pair.Trace recorded) (n x),
      v.state 0 = Pair.initial recorded → v.Fair → Epoch recorded c (v.channel c) 0 0 4 n x →
        lookup n (v.state n) = x.mark := by
  rintro ⟨lookup,sound⟩
  obtain ⟨w,n,x,y,h⟩ := collision c
  have a := sound whole n x h.safe.1.cold h.fair.1 h.first
  have b := sound w n y h.safe.2.cold h.fair.2 h.second
  rw [h.equal n (Nat.le_refl _),b] at a
  have step := h.clock.1
  omega

#assert_proof_axioms marked
#assert_proof_axioms different
#assert_proof_axioms collision
#assert_proof_axioms notStateOnly
end Q1.Progress.Native.Joint.Swap
