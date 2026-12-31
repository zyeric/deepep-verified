import W2Inversion
import W2Completed

/-! A cut with an actual old output and a future same-slot copy. Both
the positive terminal transport and the negative prefix result quantify
the very same constructed q. -/
namespace Q1.Progress.Output.Dispatch.W2
open CommVerify.DeepEP.Normal CommVerify.EventGraph Entrance
open _root_.W2.Mask
set_option maxRecDepth 32768
set_option maxHeartbeats 5800000
variable {n : Nat} {h : Q1.Progress.Evening.Provider Wrap.v n}
    {done : Wrap.v.Finished n}

def Inversion (q : Supplied Wrap.input Wrap.fits h done) :=
  ∀ c d, ∃ x y : Direct.Row Wrap.v d n, ∃ i j : Clocks,
    x.item.point.channel = c ∧ y.item.point.channel = c ∧
    x.r = 7 ∧ y.r = 7 ∧ x.item.point.index = 5 ∧ y.item.point.index = 9 ∧
    x.item.point.index%4 = y.item.point.index%4 ∧
    EveningC.At x i ∧ EveningC.At y j ∧ i.finish < j.copy ∧
    Actual Wrap.v d x.r (i.finish+1) x.item ∧
    ¬ Actual Wrap.v d y.r (i.finish+1) y.item ∧
    ¬ Wrap.v.Finished (i.finish+1) ∧
    ∀ f, q.source.g.x.cause (q.source.write d y f) ((q.source.m d).writer x (.output f)) ∧
      ∀ live : q.source.g.E → Prop, Past q.source.g.x live →
        live ((q.source.m d).writer x (.output f)) → live (q.source.write d y f)

theorem temporal (q : Supplied Wrap.input Wrap.fits h done)
    (conf : Wrap.Confirmed q) (tier : Tier q.source) : Inversion q ∧ ¬ FitsTime q.source := by
  have go : Inversion q := by
    intro c d
    obtain ⟨s,e,j,col,last,_,_,reuse0,_⟩ := conf.2.2 c d
    let y : Direct.Row Wrap.v d n := ⟨7,e,col.actual⟩
    obtain ⟨x,i,left,r,channel,five,_,lt,_⟩ := reuse0.2.2
    have right : EveningC.At y j := col.line
    have oldNow : Actual Wrap.v d x.r (i.finish+1) x.item :=
      ⟨x.actual.member,x.actual.locate,x.actual.action,left.path.finish.2⟩
    have absent : ¬ Actual Wrap.v d y.r (i.finish+1) y.item := by
      intro early
      obtain ⟨_,l⟩ := line h.cold early
      have same := l.unique col.line
      have later := l.ordered
      have seen := l.ended
      rw [same] at later seen
      omega
    refine ⟨x,y,i,j,channel,col.channel,r,rfl,five,last,?_,left,right,lt,oldNow,absent,
      fun complete => absent (CompletedCuts.actual done.complete complete.complete y.actual),?_⟩
    · change _ = e.point.index%4
      rw [five,last]
    exact fun f => ⟨tier d x y f,(block q.source tier x y left right lt).2 f⟩
  obtain ⟨x,y,i,j,_,_,_,_,_,_,_,l,r,lt,_⟩ := go 0 0
  exact ⟨go,(block q.source tier x y l r lt).1⟩

/-- Preserve the original chosen Wrap.single and its witness. Also expose
the canonical construction at that very same n,h,a with an explicit tier.
No identity of the two existentially hidden carriers is assumed. -/
theorem exampleAt :
    ∃ n, ∃ cut : Cut Wrap.v n, Fixed Wrap.v n ∧
    ∃ h : Q1.Progress.Evening.Provider Wrap.v n, ∃ a : Source Wrap.v n Wrap.input,
    Wrap.Witness h cut.done a ∧
    ∃ original q : Supplied Wrap.input Wrap.fits h cut.done,
      SameGraph Wrap.input Wrap.fits h cut.done a original ∧ Wrap.Confirmed original ∧
      SameGraph Wrap.input Wrap.fits h cut.done a q ∧ Wrap.Confirmed q ∧
      q.Indexed ∧ q.Public ∧ original.Agree q ∧ Inversion q ∧ ¬ FitsTime q.source ∧
      ∀ k, ∀ p : Q1.Progress.Evening.Provider Wrap.v k, ∀ stop : Wrap.v.Finished k,
        (reindex q p stop).Checked ∧ (reindex q p stop).source.g = q.source.g := by
  obtain ⟨n,cut,fixed,_,h,a,w,original,same,conf,_⟩ := Wrap.single
  obtain ⟨q,also,tier⟩ := witness Wrap.input Wrap.fits h cut.done a
  have ok := Wrap.confirm q
  have counter := temporal q ok tier
  exact ⟨n,cut,fixed,h,a,w,original,q,same,conf,also,ok,q.byKey,q.exported,original.agree q,
    counter.1,counter.2,fun _ p stop => ⟨(reindex q p stop).checked,preserve q p stop⟩⟩

#assert_proof_axioms temporal
#assert_proof_axioms exampleAt
#print axioms exampleAt
end Q1.Progress.Output.Dispatch.W2
