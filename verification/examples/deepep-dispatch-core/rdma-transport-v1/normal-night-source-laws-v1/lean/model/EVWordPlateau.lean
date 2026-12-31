import BFrames
import EARead

/-! A read on the native attempt clock samples a word untouched
by that same transition. No fairness, freshness or success assumed. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
open Q1.Progress.Evening (AtRead)
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {a : Input} {x y : World} {o : Attempt} {k : Site}
  {u : Q1.Progress.Run a} {i : Nat} {w : Word} {l : L}

inductive AtSite : Site → Word → Prop
  | start (s : S) (t : Nat) (d : D) : AtSite (.start s t) (.credit d s)
  | submit (d : D) (s : S) : AtSite (.submit d s) (.ready d s)
  | runHead (d : D) (r : R) : AtSite (.run d r) (.nvlHead d r)
  | runTail (d : D) (r : R) (s : S) : AtSite (.run d r) (.published d s)
  | receive (d : D) (r : R) : AtSite (.receive d r) (.nvlTail d r)
  | flag (d : D) (r : R) : AtSite (.scan d) (.retired d r)
  | report (d : D) (r : R) (s : S) : AtSite (.scan d) (.report d r s)

theorem requested (ask : x.asks a l k = some w) : AtSite k w := by
  cases k <;> simp only [World.asks] at ask
  all_goals
    repeat' first | split at ask | (cases ask <;> constructor)

/-- A failed attempt, an outstanding copy and a successful action use
the same argument. The read is at the pre-state and the event is live
at the post-state. -/
theorem stays (f : Native.Frame a x o y) (site : o.site = k) (onSite : AtSite k w) :
    w.value (y.cut a) = w.value (x.cut a) := by
  cases onSite with
  | start s t d =>
    change (y.wire d s).applied = (x.wire d s).applied
    rw [(f.data d s).2.2.1,site]
    rfl
  | submit d s =>
    change ((y.tx s).lane d).board.ready = ((x.tx s).lane d).board.ready
    rw [f.tx,site]
    rfl
  | runHead d r =>
    change (y.endp d r).window.head = (x.endp d r).window.head
    rw [f.port,site]
    simp only [Site.port,and_self,ite_true,Endpoint.tick]
    split
    · rfl
    simp only [Endpoint.go,Endpoint.write]
    split <;> rfl
  | runTail d r s =>
    change (y.wire d s).published = (x.wire d s).published
    rw [(f.data d s).2.1,site]
    rfl
  | receive d r =>
    change (y.endp d r).window.tail = (x.endp d r).window.tail
    rw [f.port,site]
    simp only [Site.port,and_self,ite_true,Endpoint.tick]
    split <;> rfl
  | flag d r =>
    change (y.endp d r).owner.retiredBit.toNat = (x.endp d r).owner.retiredBit.toNat
    rw [f.port,site]
    rfl
  | report d r s =>
    change (y.endp d r).owner.rdmaHead s = (x.endp d r).owner.rdmaHead s
    rw [f.port,site]
    rfl

theorem readPlateau (read : AtRead u i w l) :
    w.value (u.cut (i+1)) = w.value (u.cut i) :=
  stays (Native.frame (u.reached i) (u.step i)) (k := u.site i) rfl (requested read)

#assert_proof_axioms requested
#assert_proof_axioms stays
#assert_proof_axioms readPlateau
#print axioms readPlateau
end Q1.Progress.Output.Dispatch.Late.Night.AM.Eve.Pulse
