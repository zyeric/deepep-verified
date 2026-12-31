import AMFetchRead
import AMOne

/-! A concrete output persists through arbitrarily late open cuts.
In a successful continuation the logical read and the B store are
present at that cut. Both device-graph reads enter only later. -/
namespace Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
open CommVerify.EventGraph (Execution)
open CommVerify.DeepEP.Normal (F)
open _root_.W2.Stream (Posting Event)
open Q1.Progress.Evening (Provider)
open Entrance
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

variable {B : Launch} {v : Pair.Trace B} {d : D} {n k : Nat}
    {u : DLayout.SharedInput B} {fit : ∀ d, Output.Evening.Fits B d}
    {h : Provider v n} {done : v.Finished n} {z : Supplied u fit h done}

def FetchGap (z : Supplied u fit h done) (a : Visit v d n) (k : Nat) (f : F) (value : Nat) :=
  let live := W2.Full.prefixAt z k
  let out := (z.source.m d).writer a.row (.output f)
  let dev := queueRead z a.row f
  let host := DHost.sample (z.observers.host d) a.row f
  k < n ∧ a.clock.finish < k ∧ a.word u (.output f) = value ∧
  host ≠ dev ∧ (z.source.m d).read a.row (.output f) = host ∧
  live out ∧ ¬ live dev ∧ ¬ live host ∧
  (∀ p : Posting v, ∃ R, ∃ X : Execution (Event p) Nat, LocalRun u h.cold R X ∧
    StreamSample u h.cold R X k a f value) ∧
  DeviceSample z n dev out value ∧ DeviceSample z n host out value

theorem gapOfVisible {r : R} {s : S} {t j value : Nat} {f : F}
    (cut : FetchCut.Interior z) (main : Endpoint z) (host : HostSource z)
    (prior : k < n) (hit : Visible z k d r s t j f value) :
    ∃ a : Visit v d n, a.row.r = r ∧ a.row.item.key B = (s,t) ∧
      a.row.item.row B d a.row.r = j ∧ FetchGap z a k f value := by
  obtain ⟨i,key,row,wr,val⟩ := hit
  obtain ⟨item,act,time,_,ev,_⟩ := byEvent z d r i
  let x : Direct.Row v d n := ⟨r,item,act⟩
  let a : Visit v d n := ⟨x,time,ev.path.batch.line⟩
  have pos := ev.mirror.fields.matched
  obtain ⟨_,_,writer,dev,_,_⟩ := bothReads z x ev f
  have live := (_root_.W2.Mask.wr.mp wr).1
  have early : a.clock.finish < k := ((Night.restricted z x main.data.timing ev k).2 f).1.mp live
  have out : W2.Full.prefixAt z k ((z.source.m d).writer x (.output f)) := by
    rw [writer]
    exact live
  have data : a.word u (.output f) = value := dev.stored.symm.trans val
  have sample := fetchSamples cut main host a f n
  have times := fetchTimes cut main host a (Posting.now v) (Posting.now v).tick f k
  have off := Nat.not_le_of_lt prior
  refine ⟨a,rfl,pos.2.2.2.1.trans key,pos.2.2.2.2.trans row,
    prior,early,data,(queueNames z x f).1,host d x f,out,
    fun on0 => off (times.2.2.2.1.mp on0),fun on0 => off (times.2.2.2.2.2.mp on0),?_,?_,?_⟩
  · intro p
    have run := (leastRun u h.cold (linksGenerate u h.cold p) (linksSub u h.cold p)).1
    refine ⟨_,_,run,?_⟩
    rw [← data]
    exact (logicalSample u h.cold run a f k).mpr early
  · rw [← data]
    exact sample.1.mpr (Nat.le_refl _)
  rw [← data]
  exact sample.2.1.mpr (Nat.le_refl _)

open AM.One (bad fits)
theorem lateGap :
    (∀ k, Online.packed bad k = (k,.pending)) ∧
    ∃ t, ∀ k, t ≤ k →
      timeline One.u bad rfl k 0 0 0 0 0 (.x 7) 14 ∧
      ∃ w n, ∃ ok : Provider w n, ∃ first : First w n,
        let q := W2.Rise.model One.u fits ok first.1
        Move bad w k 1 ∧ Success One.u fits w n ∧ Online.packed w n = (n,.accepted) ∧
        ∃ a : Visit w 0 n, a.row.r = 0 ∧ a.row.item.key One.B = (0,0) ∧
          a.row.item.row One.B 0 a.row.r = 0 ∧ FetchGap q a k (.x 7) 14 := by
  obtain ⟨_,_,_,_,wait,t,after⟩ := One.separation
  refine ⟨wait,t,?_⟩
  intro k le
  obtain ⟨cell,w,n,ok,first,step,win,a,_,_,_,accepted,hit,_⟩ := after k le
  exact ⟨cell,w,n,ok,first,step,win,accepted,
    gapOfVisible (canonicalInterior One.u fits ok first.1) a.endpoint
      (canonicalHost One.u fits ok first.1) a.prior hit⟩

#assert_proof_axioms gapOfVisible
#assert_proof_axioms lateGap
#print axioms lateGap
end Q1.Progress.Output.Dispatch.Late.Night.AM.Channel
