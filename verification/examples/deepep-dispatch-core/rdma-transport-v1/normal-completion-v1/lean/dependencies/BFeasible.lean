import BResume

/-! Exact fair extension is a property of the retained tape. A finite
way to restore compatible scans is sufficient and also necessary. The
finite criterion does not assume the state is already complete. -/
namespace Q1.Progress.Native.Joint.Mapping
open CreditBridge
variable {B : Launch} {v : Pair.Trace B} {p q : List Choice} {z y : Pair.State}

def CanFinish (B : Launch) (p : List Choice) (z : Pair.State) :=
  ∃ v : Pair.Trace B, ∃ l : Lines v, ∃ m, Potential.Costed B p z v m ∧
    ∀ i, p.length+m ≤ i → Completed v l i

def Restorable (B : Launch) (p : List Choice) (z : Pair.State) :=
  ∃ q y, CommVerify.replay (Pair.tick B) q z = some y ∧ Fits B (p ++ q) ∧ ReadyToResume y

theorem realize (ext : Continuation B p z v) (ok : Admissible v) : CanFinish B p z := by
  have cold := ext.properties.cold
  let l := paths cold ok
  obtain ⟨m,cost⟩ := Potential.costed ext
  exact ⟨v,l,m,cost,l.persistent cold cost.ends⟩

theorem preserveFit (ran : Global B p z) (ok : Fits B p) (ready : ReadyToResume z) :
    CanFinish B p z :=
  realize (continuation ran) (enabled ran ok ready)

theorem fromLonger (ran : Global B p z)
    (more : CommVerify.replay (Pair.tick B) q z = some y) (ok : Fits B (p ++ q))
    (ready : ReadyToResume y) : CanFinish B p z := by
  have combinedRun : Global B (p ++ q) y := (concat ran q).trans more
  let w := extend B (p ++ q)
  have full := continuation combinedRun
  have le : p.length ≤ (p ++ q).length := by simp
  have kept : Realizes w p := by
    refine ⟨full.properties.cold,?_⟩
    rw [← take_tape w.offer le,show tape w.offer (p ++ q).length = p ++ q from full.same,List.take_left]
  have short := Joint.continueAt kept.init full.fair kept.keeps
  rw [kept.finalState ran] at short
  exact realize short (enabled combinedRun ok ready)

theorem criterion (ran : Global B p z) : CanFinish B p z ↔ Restorable B p z := by
  constructor
  · rintro ⟨w,l,n,cost,done⟩
    obtain ⟨q,_,tapeEq,run⟩ := cost.replay
    have real : Realizes w (p ++ q) := by
      refine ⟨cost.execution.properties.cold,?_⟩
      rw [← tapeEq,tape_length]
    refine ⟨q,_,run,(fitIff real).mpr (fun c d i _ => l.accepted c d i),?_⟩
    exact fun c d => .inl ((cost.ends.done.complete c).exited d)
  · rintro ⟨q,y,run,ok,ready⟩
    exact fromLonger ran run ok ready

theorem necessary (h : CanFinish B p z) : Fits B p ∧ Endpoint.Extendible B p z := by
  obtain ⟨w,l,n,cost,_⟩ := h
  have real : Realizes w p := ⟨cost.execution.properties.cold,cost.execution.same⟩
  have reads (k) : Reads w k := fun c d i _ => l.accepted c d i
  exact ⟨(fitIff real).mpr (reads _),w,n,cost,fun k => backed (reads k)⟩

theorem iffReady (ran : Global B p z) (ready : ReadyToResume z) :
    CanFinish B p z ↔ Fits B p :=
  ⟨fun h => (necessary h).1,fun ok => preserveFit ran ok ready⟩

theorem atCut (cold : v.state 0 = Pair.initial B) (n) (ready : ReadyToResume (v.state n)) :
    CanFinish B (tape v.offer n) (v.state n) ↔ Reads v n := by
  have a := (atPrefix v cold n).2
  rw [iffReady (allChannels v cold n) ready,fitIff a,tape_length]

theorem fromRun (cold : v.state 0 = Pair.initial B) (fair : v.Fair)
    (mapped : Admissible v) (n) : CanFinish B (tape v.offer n) (v.state n) := by
  have h := (atPrefix v cold n).1
  exact realize (((h.each v (atPrefix v cold n).2).2.2 fair).1) mapped

#assert_proof_axioms realize
#assert_proof_axioms preserveFit
#assert_proof_axioms fromLonger
#assert_proof_axioms criterion
#assert_proof_axioms necessary
#assert_proof_axioms iffReady
#assert_proof_axioms atCut
#assert_proof_axioms fromRun
end Q1.Progress.Native.Joint.Mapping
