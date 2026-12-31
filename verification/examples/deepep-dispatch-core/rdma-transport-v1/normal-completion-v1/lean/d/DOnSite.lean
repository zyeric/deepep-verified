import DSupplied
import DReused
import DJoint

/-! The old and new users, grant, publication and all host fields are
observed in the *same supplied graph*. No particular device schedule
or choice of the last sender is used by this check. -/
namespace Q1.Progress.Output.Dispatch.Wrap
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

variable {n : Nat} {ready : Q1.Progress.Evening.Provider v n} {finish : v.Finished n}
    (q : Supplied input fits ready finish)

def ReadsAt {d : D} (x : Direct.Row v d n) (t : Clocks) :=
  let z := q.placed.view (rings input ready finish fits)
  let X := q.source.g.x
  ∃ j k, Through z q.observers (q.source.m d) x j t k
      (q.source.write d x) (q.source.read d x) ∧
    ∀ f, let host := DHost.sample (q.observers.host d) x f
         let store := (q.source.m d).writer x (.output f)
         store = (z.port d).capture.ev j.1 x.r (.emit j.2 f) ∧
         X.readsFrom host = store ∧ X.readValue host = (input.bytes d).value x f

theorem sameRead {d : D} (x : Direct.Row v d n) (t : Clocks)
    (atTime : Line v d x.r n x.item t) : ReadsAt q x t := by
  have result := q.checked.1
  obtain ⟨j,w,k,walk⟩ := result.through.each d x
  have eq := walk.batch.line.unique atTime
  subst w
  refine ⟨j,k,walk,?_⟩
  intro f
  have seen := (result.same d x f).2.1
  exact ⟨seen.source.symm.trans (walk.fromPrivate f).1,seen.source,seen.value⟩

def Confirmed :=
  (∀ d, Probe q.observers d) ∧
  (∀ c d s, ∃ e t, ∃ col : Column n c d s e t,
    ReadsAt q ⟨7,e,col.actual⟩ t) ∧
  ∀ c d, ∃ s e t, ∃ col : Column n c d s e t,
    e.point.index = 9 ∧ (e.ticket%4,e.ticket/4) = (0,1) ∧
    (e.point.index%4,e.point.index/4) = (1,2) ∧
    Reused c d q.source ⟨7,e,col.actual⟩ t ∧ ReadsAt q ⟨7,e,col.actual⟩ t

theorem confirm : Confirmed q := by
  obtain ⟨_,ok⟩ := q.checked.1.through.final.together
  let cut := ok.result.cut
  refine ⟨measured ok.result,?_,?_⟩
  · intro c d s
    obtain ⟨e,t,col⟩ := witness cut c d s
    exact ⟨e,t,col,sameRead q ⟨7,e,col.actual⟩ t col.line⟩
  · intro c d
    obtain ⟨s,e,t,col,last,send,receive⟩ := generations cut c d
    exact ⟨s,e,t,col,last,send,receive,reused cut c d q.source ready col last,
      sameRead q ⟨7,e,col.actual⟩ t col.line⟩

#assert_proof_axioms sameRead
#assert_proof_axioms confirm
#print axioms confirm
end Q1.Progress.Output.Dispatch.Wrap
