import DSeed
import DResult

/-! Numeric checks on the host events of the caller's own graph, with
field, source, domain, original token and wrapping generation discriminators. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal
open N9.Handoff.Cache.Fixed.Rdma.Eight.FullJoin.SameGraph
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
variable {n : Nat} {g : Graph} {z : DeviceView v n input g} {o : Observers z} {tr : Streams v}

def Probe (o : Observers z) (d : D) :=
  let atHost := fun k f => g.x.readValue (o.host d 7 k f)
  atHost 19 (.x 7) = 33 ∧ atHost 15 (.x 7) = 25 ∧ atHost 9 (.x 7) = 32 ∧
  atHost 19 .mask = 128 ∧ atHost 19 .domain = 1 ∧
  atHost 19 (.idx 0) = (if d = 0 then 1 else Nvl.Pack.invalid) ∧
  atHost 19 (.idx 1) = (if d = 1 then 1 else Nvl.Pack.invalid) ∧
  atHost 19 (.weight 0) = (if d = 0 then 1056964608 else 0) ∧
  atHost 19 (.weight 1) = (if d = 1 then 1056964609 else 0)

theorem measured (done : z.Conclusion o tr) (d : D) : Probe o d := by
  have atKey (s : S) (t k : Nat) (yes : wants B d 7 s t)
      (q : Inverse.query B d 7 s t = some k) (f : F) :
      g.x.readValue (o.host d 7 k f) = Q.spec ((bytes d).input 7) s t f := by
    obtain ⟨e,h,key,⟨_,_,row⟩,_⟩ := (done.keys d 7 s t).mp yes
    have eq : Inverse.query B d 7 (e.key B).1 (e.key B).2 = some (e.row B d 7) :=
      Inverse.query_iff.mpr h.source
    rw [key] at eq
    have pos : e.row B d 7 = k := Option.some.inj (eq.symm.trans q)
    have val := (row.read f).value
    change g.x.readValue (o.host d 7 (e.row B d 7) f) =
      Q.spec ((bytes d).input 7) (e.key B).1 (e.key B).2 f at val
    rw [pos,key] at val
    exact val
  have x := atKey 1 9 19 (lookup 1 d 1).1 (lookup 1 d 1).2.2
  have old := atKey 1 5 15 (by unfold wants; rcases two d with rfl|rfl <;> decide +kernel)
    (DLayout.Checks.positions d).2.2.1
  have other := atKey 0 9 9 (lookup 1 d 0).1 (lookup 1 d 0).2.2
  unfold Probe
  dsimp only
  rw [x,old,other,x,x,x,x,x,x]
  rcases two d with rfl|rfl <;> decide +kernel

#assert_proof_axioms measured
#print axioms measured
end Q1.Progress.Output.Dispatch.Wrap
