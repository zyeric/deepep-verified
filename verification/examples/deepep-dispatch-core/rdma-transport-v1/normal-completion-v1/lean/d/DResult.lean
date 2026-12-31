import DClock
import DRows

/-! A single end-to-end theorem. The graph, input, cut and caller's
observed readers are fixed before selecting a domain, row or field.
No choice of an alternative receiver execution or host observation. -/
namespace Q1.Progress.Output.Dispatch
open CommVerify.DeepEP.Normal
open CreditBridge.Lift
set_option maxRecDepth 32768
set_option maxHeartbeats 2900000
variable {B : Launch} {v : Pair.Trace B} {n : Nat} {u : DLayout.SharedInput B}
  {g : Graph} {d : D} {r : R} {s : S} {t : Nat}

structure Observers (z : DeviceView v n u g) where
  host : D → DHost.Host g.E
  ordered : ∀ d, DHost.Reader g.p g.x ((z.port d).capture.map v n d) (host d)
  distinct : ∀ d (x : Direct.Row v d n) f,
    DHost.sample (host d) x f ≠ ((z.port d).capture.map v n d).read x (.output f)

namespace DeviceView
variable (z : DeviceView v n u g)

structure Row (z : DeviceView v n u g) (o : Observers z) (x : Direct.Row v d n)
    (j : (z.plan d).Event x.r) (clock : Clocks) : Prop where
  result : (z.port d).Evidence x j clock
  once : ∀ k t, (z.port d).Evidence x k t → k = j ∧ t = clock
  wrapped : 4 ≤ x.item.ticket → ∃ h, Bill v d n x.item clock h ∧
    ∀ y, Bill v d n x.item clock y → y = h
  read : ∀ f, DHost.Seen g.x ((z.port d).capture.map v n d) (o.host d) (u.bytes d) x f
  separate : ∀ f, DHost.sample (o.host d) x f ≠
    ((z.port d).capture.map v n d).read x (.output f)

structure Conclusion (z : DeviceView v n u g) (o : Observers z) (tr : Streams v) : Prop where
  cut : Cut v n
  histories : ∀ c d, let y := (tr c d).point n
    Completed (v.channel c) c d n y.atCut y.frames
  safe : ∀ d, Safe.Correct (z.runs d)
  native : ∀ d r, Result v d r n
  indices : ∀ d r, DLayout.Index v n d r (z.plan d)
  rows : ∀ d, ∀ x : Direct.Row v d n, ∃ j time, z.Row o x j time
  keys : ∀ d r s t, wants B d r s t ↔
    ∃ e, ∃ a : Actual v d r n e, e.key B = (s,t) ∧
      (∃ j time, z.Row o ⟨r,e,a⟩ j time) ∧
      ∀ f, Actual v d r n f → f.key B = (s,t) → f = e
  dense : ∀ d r i, i < (Output.keys B d r).length ↔
    ∃ e, ∃ a : Actual v d r n e, e.row B d r = i ∧
      (∃ j time, z.Row o ⟨r,e,a⟩ j time) ∧
      ∀ f, Actual v d r n f → f.row B d r = i → f = e

variable {z}
theorem row (cut : Cut v n) (o : Observers z) (x : Direct.Row v d n) :
    ∃ j time, z.Row o x j time := by
  obtain ⟨j,t,row,once⟩ := (z.port d).each cut.cold cut.done.complete x
  exact ⟨j,t,row,once,paidAt cut row.controls.line,
    (z.port d).host cut.cold cut.done.complete (o.ordered d) x,o.distinct d x⟩

theorem endToEnd (cut : Cut v n) (tr : Streams v) (o : Observers z) :
    z.Conclusion o tr := by
  refine ⟨cut,clocked cut tr,fun d => (z.port d).capture.safe,cut.rows,
    fun d => ((z.port d).finished cut.cold cut.done.complete).2.1,
    fun _ => row cut o,?_,?_⟩
  · intro d r s t
    rw [(cut.rows d r).delivery]
    constructor
    · rintro ⟨e,x,k,once⟩
      exact ⟨e,x,k,row cut o ⟨r,e,x⟩,once⟩
    · rintro ⟨e,x,k,_,once⟩
      exact ⟨e,x,k,once⟩
  · intro d r i
    rw [(cut.rows d r).rows]
    constructor
    · rintro ⟨e,x,k,once⟩
      exact ⟨e,x,k,row cut o ⟨r,e,x⟩,once⟩
    · rintro ⟨e,x,k,_,once⟩
      exact ⟨e,x,k,once⟩

#assert_proof_axioms row
#assert_proof_axioms endToEnd
#print axioms endToEnd
end DeviceView
end Q1.Progress.Output.Dispatch
