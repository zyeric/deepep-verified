import BOffset

/-! A supplied origin is not assumed cold. Every concrete prehistory
ending at it gives a whole execution with exactly the supplied future. -/
namespace Q1.Progress.Native.Joint
variable {B : Launch} {v w : Pair.Trace B} {p : List Choice}

def splice (p : List Choice) (v : Pair.Trace B) : Pair.Trace B :=
  let f := retain p (fun n => v.offer (n-p.length))
  { state := fun n c => drive (B.slice c) (Pair.initial B c) (fun j => (f j).atChannel c) n
    offer := f
    origin := .initial
    step := fun _ => rfl }

structure Joined (p : List Choice) (v w : Pair.Trace B) : Prop where
  cold : w.state 0 = Pair.initial B
  same : ∀ n, tape w.offer (p.length+n) = p ++ tape v.offer n
  offer : ∀ n, w.offer (p.length+n) = v.offer n
  state : ∀ n, w.state (p.length+n) = v.state n

theorem joinRun (before : Global B p (v.state 0)) : Joined p v (splice p v) := by
  let w := splice p v
  have keep : tape w.offer p.length = p := kept _ _
  have start : w.state p.length = v.state 0 := by
    have replay := allChannels w rfl p.length
    rw [keep] at replay
    exact Option.some.inj (replay.symm.trans before)
  have next (n) : w.offer (p.length+n) = v.offer n := by
    have eq := past p (fun j => v.offer (j-p.length)) (i := p.length+n) (by omega)
    exact eq.trans (congrArg v.offer (by omega))
  refine ⟨rfl,?_,next,?_⟩
  · intro n
    induction n with
    | zero => simpa [tape] using keep
    | succ n ih =>
      change tape w.offer (p.length+n+1) = _
      rw [tape_succ,ih,next,tape_succ v.offer,List.append_assoc]
  · intro n
    induction n with
    | zero => exact start
    | succ n ih =>
      have step := w.step (p.length+n)
      rw [next,ih,v.step] at step
      exact (Option.some.inj step).symm

theorem Joined.channel (e : Joined p v w) (c : D) :
    Offset (w.channel c) (v.channel c) p.length :=
  ⟨fun n => congrFun (e.state n) c,
    fun n => congrArg (fun o : Choice => o.atChannel c) (e.offer n)⟩

theorem Joined.fair (e : Joined p v w) : w.Fair ↔ v.Fair :=
  forall_congr' (fun c => (e.channel c).fair)

theorem Joined.safety (e : Joined p v w) (n : Nat) :
    Global B (p ++ tape v.offer n) (v.state n) ∧ Combined B (p ++ tape v.offer n) (v.state n) ∧
      AtTime w (p.length+n) := by
  have ok := safeAt w e.cold (p.length+n)
  have ran := ok.exactPrefix
  rw [e.same,e.state] at ran
  exact ⟨ran,prefixes ran,ok⟩

theorem Joined.unique (e : Joined p v w) {w' : Pair.Trace B} (e' : Joined p v w') :
    w = w' := by
  have whole (n) : tape w.offer n = tape w'.offer n ∧ w.state n = w'.state n := by
    apply agrees e.cold e'.cold (n := p.length+n) _ n (by omega)
    rw [e.same,e'.same]
  have sameOffer : w.offer = w'.offer := by
    funext n
    have eq := (whole (n+1)).1
    rw [tape_succ,tape_succ] at eq
    exact List.singleton_inj.mp (List.append_inj_right' eq rfl)
  have sameState : w.state = w'.state := funext fun n => (whole n).2
  cases w; cases w'; cases sameOffer; cases sameState; rfl

theorem Joined.stays (e : Joined p v w) (fair : v.Fair) :
    Eventually (fun n => End w (p.length+n) ∧
      (∀ c, Complete (B.slice c) ((v.channel c).cut n)) ∧
      ∀ j, n ≤ j → v.state j = v.state n) := by
  obtain ⟨k,finished⟩ := (contract w e.cold (e.fair.mpr fair)).finish
  refine ⟨k,fun n hn => ?_⟩
  have goal := finished (p.length+n) (by omega)
  refine ⟨goal,fun c => ?_,fun j ge => ?_⟩
  · rw [← (e.channel c).cuts]
    exact goal.done.complete c
  · rw [← e.state j,← e.state n]
    exact goal.done.stays _ (by omega)

#assert_proof_axioms joinRun
#assert_proof_axioms Joined.channel
#assert_proof_axioms Joined.fair
#assert_proof_axioms Joined.safety
#assert_proof_axioms Joined.unique
#assert_proof_axioms Joined.stays
end Q1.Progress.Native.Joint
