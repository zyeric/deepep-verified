import ODMissMachine

/-! An explicit generator for exactly the fixed-capacity runs. It takes
the original start witness and a raw sequence of Choices. No theorem
transports a read graph to a different trace. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
open CommVerify.EventGraph (Execution)
set_option maxRecDepth 32768
set_option maxHeartbeats 4400000
variable {B : Launch} {v : Pair.Trace B} {X : Execution Pulse.Node Nat} {x : Pair.State}
    {b i : Nat}

theorem balance (start : Pair.Reach B x) (b : Nat) (raw : Nat → Choice)
    (i : Nat) (c : D) :
    (frame B b x raw i).paid c = spent ((build start b raw).channel c) i := by
  funext w l
  induction i with
  | zero => rfl
  | succ i ih =>
    let u := (build start b raw).channel c
    change (if event u w l i then (frame B b x raw i).paid c w l + 1
        else (frame B b x raw i).paid c w l) = count (event u w l) (i+1)
    change (frame B b x raw i).paid c w l = count (event u w l) i at ih
    rw [count,ih]

theorem generated (start : Pair.Reach B x) (b : Nat) (raw : Nat → Choice) :
    Accepts (build start b raw) b := by
  intro c i
  rw [← balance start b raw i c]
  let r := frame B b x raw i
  change filtered (B.slice c) (r.state c) ((issue B b r (raw i)).atChannel c)
      (r.paid c) (limit b) = (issue B b r (raw i)).atChannel c
  rw [projects]
  exact twice _ _ _ _ _

def reference (v : Pair.Trace B) (i : Nat) : Frame :=
  ⟨v.state i,fun c => spent (v.channel c) i⟩

theorem keep (ok : Accepts v b) (i : Nat) :
    issue B b (reference v i) (v.offer i) = v.offer i := by
  let k := v.offer i
  let c := k.channel
  have fixedOffer : filtered (B.slice c) (v.state i c) (k.atChannel c)
      (spent (v.channel c) i) (limit b) = k.atChannel c := ok c i
  have atC : k.atChannel c = k.offer := ite_eq_left rfl
  rw [atC] at fixedOffer
  exact congrArg (fun o => Choice.mk c o) fixedOffer

theorem reproduce (ok : Accepts v b) (n : Nat) :
    frame B b (v.state 0) v.offer n = reference v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frame]
    change advance B (frame B b (v.state 0) v.offer n)
      (issue B b (frame B b (v.state 0) v.offer n) (v.offer n)) = reference v (n+1)
    rw [ih,keep ok]
    have state : (advance B (reference v n) (v.offer n)).state = v.state (n+1) :=
      Option.some.inj (v.step n)
    exact congrArg (fun z => Frame.mk z (reference v (n+1)).paid) state

theorem trace_ext {z : Pair.Trace B} (s : v.state = z.state) (o : v.offer = z.offer) :
    v = z := by
  cases v
  cases z
  cases s
  cases o
  rfl

theorem fixed_run (v : Pair.Trace B) (b : Nat) :
    build v.origin b v.offer = v ↔ Accepts v b := by
  constructor
  · intro eq
    have h := generated v.origin b v.offer
    rw [eq] at h
    exact h
  intro ok
  apply trace_ext
  · funext i
    exact congrArg Frame.state (reproduce ok i)
  funext i
  change issue B b (frame B b (v.state 0) v.offer i) (v.offer i) = v.offer i
  rw [reproduce ok,keep ok]

theorem fixed_retire (s : Stream v X) :
    (∃ cap, build v.origin cap v.offer = v) ↔ RetireSources v X := by
  rw [← retirement s]
  exact exists_congr (fun cap => fixed_run v cap)

#assert_proof_axioms balance
#assert_proof_axioms generated
#assert_proof_axioms keep
#assert_proof_axioms reproduce
#assert_proof_axioms trace_ext
#assert_proof_axioms fixed_run
#assert_proof_axioms fixed_retire
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Poll.Misses
