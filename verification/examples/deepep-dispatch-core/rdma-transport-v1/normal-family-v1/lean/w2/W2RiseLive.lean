import W2RiseApply
import W2ExtraStop

/-! The executable first-completion decision, a restored X flow and
an exact all-cut family. The old existential customer and sparse product
are retained; no output answer is an input. -/
namespace Q1.Progress.Output.Dispatch.W2.Rise
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open Full
set_option maxRecDepth 49152
set_option maxHeartbeats 6700000
variable {B : Launch} {v : Pair.Trace B} {n m : Nat} (u : DLayout.SharedInput B)
    (fit : ∀ d, Output.Evening.Fits B d) (h : Q1.Progress.Evening.Provider v n)
    (done : v.Finished n)

noncomputable def model := connect fit h done (Canon.cells u h.cold n)

def Flows {k : Nat} {a : DLayout.SharedInput B} {f : ∀ d, Output.Evening.Fits B d}
    {p : Q1.Progress.Evening.Provider v k} {e : v.Finished k} (q : Supplied a f p e) :=
  q.Checked ∧ q.Indexed ∧ q.Public ∧ Late.OutputAt q ∧
  Ordered.Bracket (q.placed.view (rings a p e f)) q.source.write q.source.read ∧
  Ordered.XFlow (q.placed.view (rings a p e f)) q.observers q.source.m q.source.write q.source.read

theorem usable :
    let old := fixedGraph u fit h done
    let z := model u fit h done
    Flows z ∧ Full.Complete z ∧ FitsTime z.source ∧ AllCuts z ∧
    prefixAt z = prefixAt old ∧ old.Agree z ∧
    (∀ k, ((∀ i, prefixAt z k i) ↔ v.Finished k) ∧
      (∀ d r j f, prefixAt z k (z.observers.host d r j f) ↔ v.Finished k)) := by
  intro old z
  let a := Canon.cells u h.cold n
  have ready := (Full.all u fit h done).2.2.2.1
  obtain ⟨_,_,_,_,_,_,ck,ag,rail,flow⟩ := connected fit h done a
  obtain ⟨ok,cal,same,ends⟩ := timing fit h done a ready
  exact ⟨⟨ck,z.byKey,z.exported,Late.output z,rail,flow⟩,ok,(Full.implies z ok).1,cal,same,ag,ends⟩

theorem first (control : Late.ControlAt v m n) :
    let z := model u fit h done
    Flows z ∧ FirstAt control z := by
  intro z
  obtain ⟨flow,_,_,cal,_,_,ends⟩ := usable u fit h done
  refine ⟨flow,Late.timeline control z,cal,?_,fun _ _ _ => Late.preserved _ _ _⟩
  intro k
  exact ⟨(ends k).1.trans (control.exactCuts k).symm,fun d r j f =>
    ((ends k).2 d r j f).trans (control.exactCuts k).symm⟩

theorem firstAccepted (cold : v.state 0 = Pair.initial B) (fuel i : Nat) :
    Late.Online.packed v fuel = (i,.accepted) ↔ i ≤ fuel ∧
      ∃ k, ∃ cut : Cut v k, ∃ p : Q1.Progress.Evening.Provider v k,
      ∃ a : Source v k u, ∃ q : Supplied u fit p cut.done,
      ∃ control : Late.ControlAt v i k, Late.ModelAt u fit p cut.done a q ∧ Late.Timeline control q ∧
        let z := model u fit p cut.done
        q.Agree z ∧ Flows z ∧ FirstAt control z := by
  rw [Late.detected u fit cold fuel i]
  constructor
  · rintro ⟨le,k,cut,p,a,q,control,old,track⟩
    exact ⟨le,k,cut,p,a,q,control,old,track,q.agree _,first u fit p cut.done control⟩
  rintro ⟨le,k,cut,p,a,q,control,old,track,_⟩
  exact ⟨le,k,cut,p,a,q,control,old,track⟩

theorem actual :
    ∃ k, ∃ cut : Cut Wrap.v k, ∃ p : Q1.Progress.Evening.Provider Wrap.v k,
    ∃ old : Source Wrap.v k Wrap.input, Wrap.Witness p cut.done old ∧
    ∃ orig : Supplied Wrap.input Wrap.fits p cut.done,
      SameGraph Wrap.input Wrap.fits p cut.done old orig ∧ Wrap.Confirmed orig ∧
      let y := fixedGraph Wrap.input Wrap.fits p cut.done
      let z := model Wrap.input Wrap.fits p cut.done
      Wrap.Confirmed z ∧ orig.Agree z ∧ y.Agree z ∧
      ¬ Ordered.Bracket (y.placed.view (rings Wrap.input p cut.done Wrap.fits))
        y.source.write y.source.read ∧
      Flows z ∧ AllCuts z ∧ Full.Complete z ∧ prefixAt z = prefixAt y ∧
      (∀ l, ((∀ i, prefixAt z l i) ↔ Wrap.v.Finished l)) ∧
      ∃ m, ∃ control : Late.ControlAt Wrap.v m k,
        m ≤ k ∧ Late.Online.packed Wrap.v k = (m,.accepted) ∧ FirstAt control z := by
  obtain ⟨k,cut,fixed,_,p,old,w,orig,same,conf,_⟩ := Wrap.single
  obtain ⟨e,_,col⟩ := Wrap.witness cut 1 0 1
  let x : Direct.Row Wrap.v 0 k := ⟨7,e,col.actual⟩
  let z := model Wrap.input Wrap.fits p cut.done
  have no := W2PO.Sparse.missing Wrap.fits p cut.done (Canon.cells Wrap.input p.cold k) x
  obtain ⟨flow,complete,_,allcuts,eq,ag,ends⟩ := usable Wrap.input Wrap.fits p cut.done
  obtain ⟨m,early⟩ := Q1.Progress.Output.Dispatch.earliest cut.done
  have control := Late.controlAt cut fixed p early
  have start := (first Wrap.input Wrap.fits p cut.done control).2
  have accepted := start.track.schedule k
  rw [Nat.min_eq_right control.bound,ite_eq_left control.bound] at accepted
  exact ⟨k,cut,p,old,w,orig,same,conf,Wrap.confirm z,orig.agree z,ag,no,
    flow,allcuts,complete,eq,(fun l => (ends l).1),m,control,control.bound,accepted,start⟩

#assert_proof_axioms model
#assert_proof_axioms usable
#assert_proof_axioms first
#assert_proof_axioms firstAccepted
#assert_proof_axioms actual
#print axioms firstAccepted
#print axioms actual
end Q1.Progress.Output.Dispatch.W2.Rise
